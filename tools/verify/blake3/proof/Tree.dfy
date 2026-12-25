// BLAKE3 tree algebra. Leaves keep both their byte string and their global
// chunk counter. Equality here preserves the arguments to every compression,
// without making any injectivity or other assumption about compression.
module Tree {
  type Bytes = seq<bv8>
  datatype Chunk = Chunk(index: nat, data: Bytes)
  datatype T = Leaf(x: Chunk) | Join(left: T, right: T)
  type Stack = seq<T>

  ghost function Pow(h: nat): nat
    ensures Pow(h) > 0
  {
    if h == 0 then 1 else 2 * Pow(h - 1)
  }

  ghost predicate Power(n: nat) {
    exists h: nat :: Pow(h) == n
  }

  lemma Twice(n: nat)
    requires Power(n)
    ensures Power(2*n)
  {
    var h: nat :| Pow(h) == n;
    assert Pow(h+1) == 2*n;
  }

  lemma Gap(a: nat, b: nat)
    requires Power(a) && Power(b) && a < b
    ensures 2*a <= b
  {
    var j: nat :| Pow(j) == a;
    var k: nat :| Pow(k) == b;
    PowOrder(j,k);
  }

  lemma PowOrder(j: nat, k: nat)
    ensures j < k ==> 2*Pow(j) <= Pow(k)
    ensures k <= j ==> Pow(k) <= Pow(j)
    decreases j+k
  {
    if j < k && j+1 < k { PowOrder(j,k-1); }
    if k < j { PowOrder(k,j-1); }
  }

  ghost function Leaves(t: T): seq<Chunk>
    ensures 0 < |Leaves(t)|
  {
    match t
    case Leaf(c) => [c]
    case Join(l,r) => Leaves(l) + Leaves(r)
  }

  // The left side is the largest power of two strictly below the leaf count.
  // This is the tree rule from the specification, independent of any stack.
  ghost predicate Canonical(t: T) {
    match t
    case Leaf(_) => true
    case Join(l,r) =>
      Canonical(l) && Canonical(r) && Power(|Leaves(l)|) && |Leaves(r)| <= |Leaves(l)|
  }

  lemma Unique(a: T, b: T)
    requires Canonical(a) && Canonical(b) && Leaves(a) == Leaves(b)
    ensures a == b
    decreases a
  {
    if a.Join? && b.Join? {
      var x, y := |Leaves(a.left)|, |Leaves(b.left)|;
      if x < y { Gap(x,y); }
      if y < x { Gap(y,x); }
      assert x == y;
      assert Leaves(a.left) == Leaves(a)[..x] == Leaves(b)[..y] == Leaves(b.left);
      assert Leaves(a.right) == Leaves(a)[x..] == Leaves(b)[y..] == Leaves(b.right);
      Unique(a.left,b.left);
      Unique(a.right,b.right);
    }
  }

  // The top of the stack (most recent complete subtree) is at index zero.
  ghost function Flatten(s: Stack): seq<Chunk> {
    if s == [] then [] else Flatten(s[1..]) + Leaves(s[0])
  }

  // At scale u, one unit covers u chunks. A set bit in n contributes
  // exactly one complete subtree, in order of increasing significance.
  ghost predicate Digits(s: Stack, u: nat, n: nat)
    decreases n
  {
    if n == 0 then s == []
    else if n % 2 == 0 then Digits(s, 2*u, n/2)
    else s != [] && Canonical(s[0]) && |Leaves(s[0])| == u && Digits(s[1..], 2*u, n/2)
  }

  lemma Count(s: Stack, u: nat, n: nat)
    requires Digits(s,u,n)
    ensures |Flatten(s)| == u*n
    ensures (n == 0) == (s == [])
    decreases n
  {
    if n > 0 {
      if n % 2 == 0 {
        Count(s,2*u,n/2);
        assert u*n == u*(2*(n/2)) == (2*u)*(n/2);
      } else {
        Count(s[1..],2*u,n/2);
        assert u*n == u*(2*(n/2)+1) == (2*u)*(n/2)+u;
      }
    }
  }

  lemma StackBound(s: Stack, u: nat, n: nat, bits: nat)
    requires Digits(s,u,n) && n < Pow(bits)
    ensures |s| <= bits
    decreases bits
  {
    if n > 0 {
      assert bits > 0;
      if n % 2 == 0 { StackBound(s,2*u,n/2,bits-1); }
      else { StackBound(s[1..],2*u,n/2,bits-1); }
    }
  }

  ghost function Zeros(n: nat): nat
    requires n > 0
  {
    if n % 2 == 1 then 0 else 1 + Zeros(n/2)
  }

  // Pop the low-order complete siblings, placing each to the LEFT of the
  // incoming child. This is the work performed by the trailing-zeros loop.
  ghost function Carry(s: Stack, t: T, merges: nat): Stack
    requires merges <= |s|
  {
    if merges == 0 then [t]+s else Carry(s[1..], Join(s[0],t), merges-1)
  }

  lemma Push(s: Stack, t: T, u: nat, n: nat)
    requires Digits(s,u,n) && Power(u)
    requires Canonical(t) && |Leaves(t)| == u
    ensures Zeros(n+1) <= |s|
    ensures Digits(Carry(s,t,Zeros(n+1)),u,n+1)
    ensures Flatten(Carry(s,t,Zeros(n+1))) == Flatten(s)+Leaves(t)
    decreases n
  {
    if n % 2 == 0 {
      assert Digits(s,2*u,n/2);
      assert ([t]+s)[1..] == s;
      assert Zeros(n+1) == 0;
    } else {
      Twice(u);
      Push(s[1..],Join(s[0],t),2*u,n/2);
      assert (n+1)/2 == n/2+1;
      assert Zeros(n+1) == Zeros(n/2+1)+1;
      assert Flatten(s[1..]) + (Leaves(s[0])+Leaves(t)) == Flatten(s)+Leaves(t);
    }
  }

  ghost function Fold(s: Stack, right: T): T {
    if s == [] then right else Fold(s[1..], Join(s[0],right))
  }

  lemma Finish(s: Stack, u: nat, n: nat, right: T)
    requires Digits(s,u,n) && Power(u)
    requires Canonical(right) && |Leaves(right)| <= u
    ensures Canonical(Fold(s,right))
    ensures Leaves(Fold(s,right)) == Flatten(s) + Leaves(right)
    decreases n
  {
    if n > 0 {
      Twice(u);
      if n % 2 == 0 { Finish(s,2*u,n/2,right); }
      else {
        Finish(s[1..],2*u,n/2,Join(s[0],right));
        assert Flatten(s[1..]) + (Leaves(s[0])+Leaves(right)) == Flatten(s)+Leaves(right);
      }
    }
  }

  lemma FinishFull(s: Stack, u: nat, n: nat)
    requires Digits(s,u,n) && Power(u) && n > 0
    ensures s != []
    ensures Canonical(Fold(s[1..],s[0]))
    ensures Leaves(Fold(s[1..],s[0])) == Flatten(s)
    decreases n
  {
    Twice(u);
    if n % 2 == 0 { FinishFull(s,2*u,n/2); }
    else { Finish(s[1..],2*u,n/2,s[0]); }
  }
}
