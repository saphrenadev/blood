include "State.dfy"
include "Groups.dfy"

module Batches {
  import opened Tree
  import opened Forest
  import opened Reference
  import opened Storage
  import opened State
  import opened Rows
  import opened Groups

  // A change to the forest alone at an exact chunk boundary preserves
  // the other fields, including the mode and the empty chunk CV.
  lemma Extend(m: Mode, h: S, data: Bytes, span: Bytes, s: Stack) returns (out: S)
    requires Valid(m,h,data) && Aligned(h)
    requires |span| % 1024 == 0 && |data|+|span| < Limit
    requires Digits(s,1,h.chunks+|span|/1024)
    requires Flatten(s) == Flatten(h.stack)+Complete(span,h.chunks)
    ensures out == h.(chunks := h.chunks+|span|/1024,stack := s)
    ensures Valid(m,out,data+span) && Aligned(out)
  {
    var n := h.chunks+|span|/1024;
    out := h.(chunks := n,stack := s);
    Capacity();
    StackBound(s,1,n,54);
    assert data[..1024*h.chunks] == data;
    assert data[1024*h.chunks..1024*h.chunks] == [];
    PrefixEmpty(m,h.chunks);
    PrefixEmpty(m,n);
    assert (data+span)[..n*1024] == data+span;
    assert (data+span)[n*1024..n*1024] == [];
    assert (data+span)[n*1024..] == [];
    Append(data,span,0);
  }

  lemma ChunkAt(span: Bytes, start: nat, i: nat)
    requires |span| % 1024 == 0 && i < |span|/1024
    ensures Complete(span,start)[i] == Chunk(start+i,span[1024*i..1024*(i+1)])
  {}

  // Unaligned groups and the scalar tail push lanes one at a time.
  lemma PushLanes(m: Mode, h: S, data: Bytes, span: Bytes) returns (out: S)
    requires Valid(m,h,data) && Aligned(h)
    requires |span| % 1024 == 0 && |data|+|span| < Limit
    ensures Valid(m,out,data+span) && Aligned(out)
    ensures out.chunks == h.chunks+|span|/1024
  {
    var leaves := Complete(span,h.chunks);
    var cvs := MapLeaves(m,leaves);
    var s := h.stack;
    var k := 0;
    while k < |leaves|
      invariant 0 <= k <= |leaves|
      invariant Digits(s,1,h.chunks+k)
      invariant Flatten(s) == Flatten(h.stack)+leaves[..k]
    {
      ChunkAt(span,h.chunks,k);
      var t := Leaf(leaves[k]);
      assert ValueOf(m,t) == cvs[k];
      assert h.chunks+k+1 < MaxChunks;
      s := PushCV(m,s,h.chunks+k,t);
      assert leaves[..k]+[leaves[k]] == leaves[..k+1];
      k := k+1;
    }
    assert leaves[..k] == leaves;
    out := Extend(m,h,data,span,s);
  }

  lemma PushPower(m: Mode, h: S, data: Bytes, span: Bytes, d: nat) returns (out: S)
    requires Valid(m,h,data) && Aligned(h) && d < 54
    requires |span| == 1024*Pow(d) && h.chunks % Pow(d) == 0
    requires |data| + |span| < Limit
    ensures Valid(m,out,data+span) && Aligned(out)
    ensures out.chunks == h.chunks+Pow(d)
  {
    var t := TreeOf(Complete(span,h.chunks));
    Load(m,t,d);
    if d > 0 { CollapseCorrect(m,t,d); }
    var s := PushSubtree(m,h.stack,h.chunks,t,d);
    out := Extend(m,h,data,span,s);
  }

  // Build the power-of-two batch stack, retaining the actual chunk
  // indexes even in a subtree whose starting counter is nonzero.
  lemma Accumulate(m: Mode, start: nat, span: Bytes, d: nat, height: nat, count: nat)
      returns (s: Stack)
    requires d > 0 && |span| == 1024*Units(count,d)
    requires count <= Pow(height)
    ensures Packed(s,d) && Digits(s,Pow(d),count) && |s| <= height+1
    ensures Flatten(s) == Complete(span,start)
  {
    var b := 0;
    var at := 0;
    var width := Pow(d);
    s := [];
    Value(count,d);
    Value(0,d);
    assert Complete([],start) == [];
    while b < count
      invariant 0 <= b <= count && at == 1024*Units(b,d) && 0 <= at <= |span|
      invariant Packed(s,d) && Digits(s,width,b) && |s| <= height+1
      invariant Flatten(s) == Complete(span[..at],start)
    {
      var next := at+1024*width;
      Value(b,d);
      Value(b+1,d);
      assert (b+1)*width == b*width+width;
      if b+1 < count { Increasing(b+1,count,width); }
      assert next <= |span|;
      var bytes := span[at..next];
      var first := start+Units(b,d);
      var t := TreeOf(Complete(bytes,first));
      s := AddGroup(m,s,b,d,height,t);
      Append(span[..at],bytes,start);
      assert span[..at]+bytes == span[..next];
      at := next;
      b := b+1;
    }
    assert span[..at] == span;
  }

  lemma {:isolate_assertions} {:fuel Digits,0,0} {:fuel Pow,0,0} PushGroups(m: Mode, h: S, data: Bytes, span: Bytes,
      d: nat, shift: nat, count: nat) returns (out: S)
    requires Valid(m,h,data) && Aligned(h) && (d == 2 || d == 4)
    requires |span| == 1024*Units(count,d) && count <= Pow(shift)
    requires h.chunks % Pow(d+shift) == 0 && |data|+|span| < Limit
    ensures Valid(m,out,data+span) && Aligned(out)
    ensures out.chunks == h.chunks+Units(count,d)
  {
    var high := h.chunks/Pow(d+shift);
    AlignedCount(h.chunks,Pow(d+shift));
    Value(high,d+shift);
    assert h.chunks == high*Pow(d+shift);
    assert h.chunks == Units(high,d+shift);
    var groups := Accumulate(m,h.chunks,span,d,shift,count);
    Capacity();
    var s := FlushCorrect(h.stack,high,groups,count,d,shift,54);
    CollapseEach(m,groups,d);
    if count == Pow(shift) {
      MergeCorrect(m,h.stack,groups[0],Zeros(high+1));
    } else {
      StoreAppend(m,h.stack,groups);
      assert CollapseStack(m,groups,d) == Store(m,groups);
      if count > 0 {
        assert Power(Pow(d));
        FinishFull(groups,Pow(d),count);
        assert |CollapseStack(m,groups,d)| == |groups| > 0;
      }
      var cells, chunks := ShortFlush(Store(m,h.stack),CollapseStack(m,groups,d),h.chunks,d,count,Pow(shift));
      Value(count,d);
      assert cells == Store(m,s);
      assert chunks == h.chunks+Units(count,d);
    }
    assert |span|/1024 == Units(count,d);
    assert Digits(s,1,Units(high,d+shift)+Units(count,d));
    assert Digits(s,1,h.chunks+|span|/1024);
    assert Flatten(s) == Flatten(h.stack)+Complete(span,h.chunks);
    out := Extend(m,h,data,span,s);
  }
}
