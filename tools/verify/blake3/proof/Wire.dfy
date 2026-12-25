include "Stack.dfy"
include "Output.dfy"

// Bridge.cry proves the word/byte equations for this interface. A compressor
// is only required to agree on calls whose arguments fit the public widths.
// Show that changing its values elsewhere cannot change an API result.
module Wire {
  import opened Tree
  import opened Reference
  import opened Storage
  import Output

  type Raw = (CV, Block, bv64, bv32, bv32) -> Block

  ghost predicate Fits(o: Node) {
    o.counter < Limit && o.len <= 64
  }

  ghost opaque function Invoke(raw: Raw, o: Node): Block
    requires Fits(o)
  {
    raw(o.cv,o.block,o.counter as bv64,o.len as bv32,o.flags)
  }

  ghost function Extend(raw: Raw, other: Compressor): Compressor {
    (o: Node) => if Fits(o) then Invoke(raw,o) else other(o)
  }

  lemma Supplied(raw: Raw, other: Compressor, o: Node)
    requires Fits(o)
    ensures Extend(raw,other)(o) == Invoke(raw,o)
  {}

  ghost predicate Agree(c: Compressor, d: Compressor) {
    forall o: Node | Fits(o) :: c(o) == d(o)
  }

  ghost predicate Same(m: Mode, n: Mode) {
    m.key == n.key && m.flags == n.flags && Agree(m.compress,n.compress)
  }

  lemma Encoding(raw: Raw, f: Compressor, g: Compressor)
    ensures Agree(Extend(raw,f),Extend(raw,g))
  {
    forall o: Node | Fits(o)
      ensures Extend(raw,f)(o) == Extend(raw,g)(o)
    {
      Supplied(raw,f,o);
      Supplied(raw,g,o);
    }
  }

  lemma Shared(c: Compressor, d: Compressor, o: Node)
    requires Agree(c,d) && Fits(o)
    ensures Chain(c,o) == Chain(d,o)
  {
    reveal Chain();
  }

  lemma CommonStep(m: Mode, n: Mode, t: nat, cv: CV, b: Block, i: nat)
    requires Same(m,n) && t < Limit
    ensures FoldBlock(m,t,cv,b,i) == FoldBlock(n,t,cv,b,i)
  {
    var o := N(cv,b,t,64,m.flags | Start(i));
    FoldEquals(m,t,cv,b,i);
    FoldEquals(n,t,cv,b,i);
    assert o == N(cv,b,t,64,n.flags | Start(i));
    assert FoldBlock(m,t,cv,b,i) == Chain(m.compress,o);
    assert FoldBlock(n,t,cv,b,i) == Chain(n.compress,o);
    Shared(m.compress,n.compress,o);
  }

  lemma {:isolate_assertions} Blocks(m: Mode, n: Mode, t: nat, data: Bytes)
    requires Same(m,n) && t < Limit && |data| % 64 == 0
    ensures Prefix(m,t,data) == Prefix(n,t,data)
    decreases |data|
  {
    if data == [] {
      PrefixEmpty(m,t);
      PrefixEmpty(n,t);
    } else {
      var j := |data|-64;
      Blocks(m,n,t,data[..j]);
      var cv := Prefix(m,t,data[..j]);
      PrefixStep(m,t,data);
      PrefixStep(n,t,data);
      CommonStep(m,n,t,cv,data[j..],j/64);
      assert cv == Prefix(n,t,data[..j]);
      assert Prefix(n,t,data) == FoldBlock(n,t,cv,data[j..],j/64);
      assert Prefix(m,t,data) == FoldBlock(m,t,cv,data[j..],j/64);
    }
  }

  ghost predicate Bounded(xs: seq<Chunk>) {
    forall x | x in xs :: x.index < Limit && |x.data| <= 1024
  }

  lemma {:isolate_assertions} CommonLeaf(m: Mode, n: Mode, x: Chunk)
    requires Same(m,n) && x.index < Limit && |x.data| <= 1024
    ensures LeafNode(m,x) == LeafNode(n,x) && Fits(LeafNode(m,x))
  {
    var j := LastStart(|x.data|,64);
    Blocks(m,n,x.index,x.data[..j]);
    var cv := Prefix(m,x.index,x.data[..j]);
    var b := Pad(x.data[j..]);
    var flags := m.flags | Start(j/64) | 2;
    var o := N(cv,b,x.index,|x.data|-j,flags);
    assert m.flags == n.flags;
    assert flags == n.flags | Start(j/64) | 2;
    assert o == LeafNode(m,x);
    assert o == LeafNode(n,x);
    assert Fits(o);
  }

  lemma CommonParent(m: Mode, n: Mode, l: CV, r: CV)
    requires Same(m,n)
    ensures Parent(m,l,r) == Parent(n,l,r) && Fits(Parent(m,l,r))
  {
    reveal Parent();
    assert m.flags == n.flags;
    assert m.key == n.key;
    assert m.flags | 4 == n.flags | 4;
  }

  lemma {:isolate_assertions} Walk(m: Mode, n: Mode, t: T)
    requires Same(m,n) && Bounded(Leaves(t))
    ensures Fits(Eval(m,t)) && Eval(m,t) == Eval(n,t)
    ensures ValueOf(m,t) == ValueOf(n,t)
    decreases t
  {
    match t {
      case Leaf(x) =>
        assert x in Leaves(t);
        assert x.index < Limit;
        CommonLeaf(m,n,x);
      case Join(l,r) =>
        assert forall x | x in Leaves(l) :: x in Leaves(t);
        assert forall x | x in Leaves(r) :: x in Leaves(t);
        Walk(m,n,l);
        Walk(m,n,r);
        CommonParent(m,n,ValueOf(m,l),ValueOf(m,r));
        assert Eval(m,t) == Parent(m,ValueOf(m,l),ValueOf(m,r));
        assert Eval(n,t) == Parent(n,ValueOf(n,l),ValueOf(n,r));
        assert Eval(m,t) == Eval(n,t) && Fits(Eval(m,t));
    }
    Shared(m.compress,n.compress,Eval(m,t));
  }

  lemma Bounds(data: Bytes, t: nat)
    requires |data| % 1024 == 0 && t+|data|/1024 <= Limit
    ensures Bounded(Complete(data,t))
  {
    var xs := Complete(data,t);
    forall x | x in xs
      ensures x.index < Limit && |x.data| <= 1024
    {
      var i :| 0 <= i < |xs| && xs[i] == x;
      assert x == Chunk(t+i,data[1024*i..1024*(i+1)]);
    }
  }

  lemma Rightmost(data: Bytes)
    requires |data| < Limit
    ensures Bounded(Parts(data))
  {
    var j := LastStart(|data|,1024);
    Bounds(data[..j],0);
    var final := Chunk(j/1024,data[j..]);
    forall x | x in Parts(data)
      ensures x.index < Limit && |x.data| <= 1024
    {
      if x != final {
        assert x in Complete(data[..j],0);
      }
    }
  }

  lemma {:isolate_assertions} SameOutput(c: Compressor, d: Compressor, o: Node, i: nat)
    requires Agree(c,d) && Fits(o) && i < Limit
    ensures OutputBlock(c,o,i) == OutputBlock(d,o,i)
  {
    var current := N(o.cv,o.block,i,o.len,o.flags | 8);
    assert Fits(current);
    assert c(current) == d(current);
    assert OutputBlock(c,o,i) == c(current);
    assert OutputBlock(d,o,i) == d(current);
  }

  lemma SameStream(c: Compressor, d: Compressor, o: Node, length: nat)
    requires Agree(c,d) && Fits(o) && length < Limit
    ensures Output.Xof(c,o,length) == Output.Xof(d,o,length)
  {
    var a := Output.Xof(c,o,length);
    var b := Output.Xof(d,o,length);
    forall i | 0 <= i < length
      ensures a[i] == b[i]
    {
      SameOutput(c,d,o,i/64);
    }
    assert a == b;
  }

  lemma {:isolate_assertions} Results(m: Mode, n: Mode, data: Bytes, length: nat)
    requires Same(m,n) && |data| < Limit && length < Limit
    ensures Root(m,data) == Root(n,data) && Fits(Root(m,data))
    ensures Hash(m,data) == Hash(n,data)
    ensures Output.Xof(m.compress,Root(m,data),length) == Output.Xof(n.compress,Root(n,data),length)
  {
    Rightmost(data);
    Walk(m,n,TreeOf(Parts(data)));
    var o := Root(m,data);
    assert o == Root(n,data) && Fits(o);
    SameOutput(m.compress,n.compress,o,0);
    SameStream(m.compress,n.compress,o,length);
  }
}
