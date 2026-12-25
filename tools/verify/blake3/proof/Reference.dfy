include "Tree.dfy"

// An independent, length-parametric specification. Instantiate compress with
// the little-endian 64-byte result of Blake3.cry's compress. The proofs
// quantify over *every* pure compression function of this type.
module Reference {
  import opened Tree
  type CV = b: Bytes | |b| == 32 witness seq(32, i => 0)
  type Block = b: Bytes | |b| == 64 witness seq(64, i => 0)
  datatype Node = N(cv: CV, block: Block, counter: nat, len: nat, flags: bv32)
  type Compressor = Node -> Block
  datatype Mode = M(compress: Compressor, key: CV, flags: bv32)

  ghost opaque function Chain(c: Compressor, node: Node): CV {
    c(node)[..32]
  }

  ghost function OutputBlock(c: Compressor, node: Node, t: nat): Block {
    c(N(node.cv,node.block,t,node.len,node.flags | 8))
  }

  ghost function Digest(c: Compressor, node: Node): CV {
    OutputBlock(c,node,0)[..32]
  }

  ghost function Pad(b: Bytes): Block
    requires |b| <= 64
  {
    b + seq(64-|b|, i => 0)
  }

  ghost function Start(i: nat): bv32 {
    if i == 0 then 1 else 0
  }

  ghost opaque function FoldBlock(m: Mode, t: nat, prev: CV, b: Block, i: nat): CV {
    Chain(m.compress,N(prev,b,t,64,m.flags | Start(i)))
  }

  lemma FoldEquals(m: Mode, t: nat, prev: CV, b: Block, i: nat)
    ensures FoldBlock(m,t,prev,b,i) == Chain(m.compress,N(prev,b,t,64,m.flags | Start(i)))
  {
    reveal FoldBlock();
  }

  // Fold exactly the nonfinal blocks. LastStart reserves a full block
  // when the message is a nonempty multiple of 64.
  ghost opaque function Prefix(m: Mode, t: nat, data: Bytes): CV
    requires |data| % 64 == 0
    decreases |data|
  {
    if data == [] then m.key
    else var j := |data|-64;
      FoldBlock(m,t,Prefix(m,t,data[..j]),data[j..],j/64)
  }

  lemma PrefixEmpty(m: Mode, t: nat)
    ensures Prefix(m,t,[]) == m.key
  {
    reveal Prefix();
  }

  lemma {:isolate_assertions} PrefixStep(m: Mode, t: nat, data: Bytes)
    requires |data| >= 64 && |data| % 64 == 0
    ensures Prefix(m,t,data) == FoldBlock(m,t,Prefix(m,t,data[..|data|-64]),data[|data|-64..],(|data|-64)/64)
  {
    var j := |data|-64;
    assert data != [];
    reveal Prefix();
    assert Prefix(m,t,data) == FoldBlock(m,t,Prefix(m,t,data[..j]),data[j..],j/64);
  }

  ghost function LastStart(n: nat, unit: nat): nat
    requires unit == 64 || unit == 1024
    ensures LastStart(n,unit) <= n <= LastStart(n,unit)+unit
    ensures LastStart(n,unit) % unit == 0
    ensures n > 0 ==> LastStart(n,unit) < n
  {
    if n == 0 then 0 else (n-1)/unit*unit
  }

  ghost function LeafNode(m: Mode, x: Chunk): Node {
    var j := LastStart(|x.data|,64);
    N(Prefix(m,x.index,x.data[..j]), Pad(x.data[j..]), x.index, |x.data|-j,
      m.flags | Start(j/64) | 2)
  }

  ghost opaque function Parent(m: Mode, l: CV, r: CV): Node {
    N(m.key,l+r,0,64,m.flags | 4)
  }

  ghost function Eval(m: Mode, t: T): Node {
    match t
    case Leaf(x) => LeafNode(m,x)
    case Join(l,r) => Parent(m,Chain(m.compress,Eval(m,l)),Chain(m.compress,Eval(m,r)))
  }

  ghost function ValueOf(m: Mode, t: T): CV {
    Chain(m.compress,Eval(m,t))
  }

  // Power-of-two split strictly below n. This definition has no reference
  // to a stack, carry, SIMD width, or choice of input segmentation.
  ghost function Split(n: nat): nat
    requires n >= 2
    ensures Power(Split(n)) && 1 <= Split(n) < n <= 2*Split(n)
    decreases n
  {
    if n == 2 then
      assert Pow(0) == 1;
      1
    else
      var half := Split((n+1)/2);
      Twice(half);
      2*half
  }

  ghost function TreeOf(xs: seq<Chunk>): T
    requires xs != []
    ensures Canonical(TreeOf(xs)) && Leaves(TreeOf(xs)) == xs
    decreases |xs|
  {
    if |xs| == 1 then
      assert xs == [xs[0]];
      Leaf(xs[0])
    else
      var k := Split(|xs|);
      assert xs == xs[..k]+xs[k..];
      Join(TreeOf(xs[..k]),TreeOf(xs[k..]))
  }

  ghost function Complete(data: Bytes, start: nat): seq<Chunk>
    requires |data| % 1024 == 0
    ensures |Complete(data,start)| == |data|/1024
  {
    seq(|data|/1024, i requires 0 <= i < |data|/1024 =>
      Chunk(start+i,data[1024*i..1024*(i+1)]))
  }

  lemma Append(a: Bytes, b: Bytes, start: nat)
    requires |a| % 1024 == 0 && |b| % 1024 == 0
    ensures Complete(a+b,start) == Complete(a,start)+Complete(b,start+|a|/1024)
  {
    var xs := Complete(a+b,start);
    var ys := Complete(a,start)+Complete(b,start+|a|/1024);
    forall i | 0 <= i < |xs|
      ensures xs[i] == ys[i]
    {
      if i < |a|/1024 {
        assert (a+b)[1024*i..1024*(i+1)] == a[1024*i..1024*(i+1)];
      } else {
        var j := i-|a|/1024;
        assert (a+b)[|a|..] == b;
        assert 1024*i == |a|+1024*j;
        assert (a+b)[1024*i..1024*(i+1)] == (a+b)[|a|..][1024*j..1024*(j+1)];
        assert (a+b)[1024*i..1024*(i+1)] == b[1024*j..1024*(j+1)];
        assert ys[i] == Complete(b,start+|a|/1024)[j];
      }
    }
    assert xs == ys;
  }

  lemma Single(b: Bytes, start: nat)
    requires |b| == 1024
    ensures Complete(b,start) == [Chunk(start,b)]
  {
    assert b[0..1024] == b;
    assert Complete(b,start)[0] == Chunk(start,b);
  }

  ghost function Parts(data: Bytes): seq<Chunk>
    ensures Parts(data) != []
  {
    var j := LastStart(|data|,1024);
    Complete(data[..j],0) + [Chunk(j/1024,data[j..])]
  }

  lemma Exact(data: Bytes)
    requires |data| > 0 && |data| % 1024 == 0
    ensures Parts(data) == Complete(data,0)
  {
    var j := LastStart(|data|,1024);
    assert j+1024 == |data|;
    Append(data[..j],data[j..],0);
    Single(data[j..],j/1024);
    assert data == data[..j]+data[j..];
  }

  ghost function Root(m: Mode, data: Bytes): Node {
    Eval(m,TreeOf(Parts(data)))
  }

  ghost function Hash(m: Mode, data: Bytes): CV {
    Digest(m.compress,Root(m,data))
  }
}
