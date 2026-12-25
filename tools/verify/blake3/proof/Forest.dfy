include "Tree.dfy"

// Aligned subtree pushes, shifts, and the two-level SIMD stack.
module Forest {
  import opened Tree

  lemma PowAdd(a: nat, b: nat)
    ensures Pow(a+b) == Pow(a)*Pow(b)
    decreases b
  {
    if b > 0 {
      PowAdd(a,b-1);
      assert Pow(a)*Pow(b) == Pow(a)*(2*Pow(b-1)) == 2*(Pow(a)*Pow(b-1));
    }
  }

  lemma Double(x: nat, shift: nat)
    requires 0 < shift
    ensures x*Pow(shift) == 2*(x*Pow(shift-1))
    ensures x*Pow(shift) == (2*x)*Pow(shift-1)
  {
    assert Pow(shift) == 2*Pow(shift-1);
  }

  lemma AtScale(s: Stack, u: nat, blocks: nat, shift: nat)
    ensures Digits(s,u,blocks*Pow(shift)) == Digits(s,u*Pow(shift),blocks)
    decreases shift
  {
    if shift > 0 {
      Double(u,shift);
      Double(blocks,shift);
      var half := Pow(shift-1);
      assert blocks*Pow(shift) == blocks*(2*half) == 2*(blocks*half);
      assert u*Pow(shift) == u*(2*half) == (2*u)*half;
      var n := blocks*Pow(shift);
      assert n/2 == blocks*half && n%2 == 0;
      assert Digits(s,u,n) == Digits(s,2*u,n/2);
      AtScale(s,2*u,blocks,shift-1);
    }
  }

  lemma Concat(a: Stack, b: Stack)
    ensures Flatten(b+a) == Flatten(a)+Flatten(b)
    decreases |b|
  {
    if b != [] {
      assert (b+a)[0] == b[0];
      assert (b+a)[1..] == b[1..]+a;
      Concat(a,b[1..]);
      assert (Flatten(a)+Flatten(b[1..]))+Leaves(b[0]) == Flatten(a)+Flatten(b);
    } else { assert b+a == a; }
  }

  // A partially filled batch occupies only digits below shift. Therefore
  // copying its stack on top of an aligned stack needs no carry.
  lemma Splice(older: Stack, newer: Stack, u: nat, shift: nat, high: nat, low: nat)
    requires Digits(older,u*Pow(shift),high)
    requires Digits(newer,u,low) && low < Pow(shift)
    ensures Digits(newer+older,u,high*Pow(shift)+low)
    ensures Flatten(newer+older) == Flatten(older)+Flatten(newer)
    decreases shift
  {
    Concat(older,newer);
    if low == 0 {
      AtScale(older,u,high,shift);
      assert newer == [];
      assert newer+older == older;
    } else {
      assert shift > 0;
      Double(high,shift);
      Double(u,shift);
      var half := Pow(shift-1);
      assert u*Pow(shift) == (2*u)*half;
      var z := high*Pow(shift)+low;
      assert high*Pow(shift) == high*(2*half) == 2*(high*half);
      assert z/2 == high*half + low/2 && z%2 == low%2;
      if low%2 == 0 {
        Splice(older,newer,2*u,shift-1,high,low/2);
      } else {
        assert (newer+older)[0] == newer[0];
        assert (newer+older)[1..] == newer[1..]+older;
        Splice(older,newer[1..],2*u,shift-1,high,low/2);
      }
    }
  }

  lemma One(s: Stack, n: nat, shift: nat)
    requires Digits(s,n,Pow(shift))
    ensures |s| == 1 && Canonical(s[0]) && |Leaves(s[0])| == n*Pow(shift)
    ensures Leaves(s[0]) == Flatten(s)
  {
    AtScale(s,n,1,shift);
    assert Digits(s,n*Pow(shift),1);
    assert s[1..] == [];
  }

  lemma CarryLength(s: Stack, t: T, k: nat)
    requires k <= |s|
    ensures |Carry(s,t,k)| == |s| - k + 1
    decreases k
  {
    if k != 0 { CarryLength(s[1..],Join(s[0],t),k-1); }
  }

  // Add one complete aligned subtree to the ordinary CV stack. Expressing
  // the aligned counter as high * 2^shift avoids any division on the data.
  lemma PushAligned(s: Stack, high: nat, t: T, shift: nat, bits: nat)
    requires Digits(s,1,high*Pow(shift))
    requires (high+1)*Pow(shift) < Pow(bits)
    requires Canonical(t) && |Leaves(t)| == Pow(shift)
    ensures Zeros(high+1) <= |s| && |s| - Zeros(high+1) < bits
    ensures Digits(Carry(s,t,Zeros(high+1)),1,(high+1)*Pow(shift))
    ensures Flatten(Carry(s,t,Zeros(high+1))) == Flatten(s)+Leaves(t)
  {
    var u := Pow(shift);
    AtScale(s,1,high,shift);
    assert Power(u);
    Push(s,t,u,high);
    var merged := Carry(s,t,Zeros(high+1));
    AtScale(merged,1,high+1,shift);
    StackBound(merged,1,(high+1)*u,bits);
    CarryLength(s,t,Zeros(high+1));
  }

  lemma HighBound(high: nat, shift: nat, bits: nat)
    requires shift > 0 && bits > 0 && high*Pow(shift) < Pow(bits)
    ensures high < Pow(bits-1)
  {
    PowOrder(0,shift);
    assert 2 <= Pow(shift);
    assert high*Pow(shift) >= 2*high;
  }

  lemma ScaledCount(high: nat, b: nat, lanes: nat, shift: nat)
    ensures (high*Pow(shift)+b)*Pow(lanes) == high*Pow(lanes+shift)+b*Pow(lanes)
    ensures b == Pow(shift) ==> high*Pow(lanes+shift)+b*Pow(lanes) == (high+1)*Pow(lanes+shift)
    ensures high*Pow(lanes+shift) <= high*Pow(lanes+shift)+b*Pow(lanes)
  {
    PowAdd(lanes,shift);
    assert (high*Pow(shift)+b)*Pow(lanes) ==
           high*(Pow(shift)*Pow(lanes)) + b*Pow(lanes);
  }

  ghost opaque function Units(n: nat, h: nat): nat {
    n * Pow(h)
  }

  lemma Value(n: nat, h: nat)
    ensures Units(n,h) == n*Pow(h)
  {
    reveal Units();
  }

  // The output is a carry on a full batch and a simple stack concatenation
  // for a short batch. The proof establishes the index guards at both sites.
  lemma {:fuel Digits,0,0} {:fuel Pow,0,0} {:fuel Flatten,0,0} FlushCorrect(s: Stack, high: nat, groups: Stack, b: nat, lanes: nat, shift: nat, bits: nat)
      returns (out: Stack)
    requires lanes >= 1 && bits > 0
    requires Digits(s,1,Units(high,lanes+shift))
    requires Digits(groups,Pow(lanes),b) && b <= Pow(shift)
    requires Units(high,lanes+shift) + Units(b,lanes) < Pow(bits)
    ensures Digits(out,1,Units(high,lanes+shift)+Units(b,lanes))
    ensures Flatten(out) == Flatten(s)+Flatten(groups)
    ensures |groups| + |s| <= bits
    ensures b == Pow(shift) ==> (|groups| == 1 && Zeros(high+1) <= |s| &&
      out == Carry(s,groups[0],Zeros(high+1)))
    ensures b < Pow(shift) ==> out == groups+s
  {
    Value(high,lanes+shift);
    Value(high,shift);
    Value(b,lanes);
    var u := Pow(lanes);
    var w := Pow(lanes+shift);
    PowAdd(lanes,shift);
    ScaledCount(high,b,lanes,shift);
    AtScale(s,1,high,lanes+shift);
    assert Digits(s,w,high);
    if b == Pow(shift) {
      One(groups,u,shift);
      assert |Leaves(groups[0])| == w;
      PushAligned(s,high,groups[0],lanes+shift,bits);
      out := Carry(s,groups[0],Zeros(high+1));
      HighBound(high,lanes+shift,bits);
      StackBound(s,w,high,bits-1);
    } else {
      Splice(s,groups,u,shift,high,b);
      out := groups+s;
      AtScale(out,1,Units(high,shift)+b,lanes);
      StackBound(out,1,Units(high,lanes+shift)+Units(b,lanes),bits);
    }
  }
}
