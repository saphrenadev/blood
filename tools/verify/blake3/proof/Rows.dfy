include "Stack.dfy"

// A row is a sequence of lane CVs. Blood physically transposes its words.
// Adjacent-pair reduction and extraction are shown against this order by
// the SIMD, collapse and stack-merge proofs in SAW.
module Rows {
  import opened Tree
  import opened Reference

  ghost predicate Deep(t: T, d: nat) {
    d == 0 || (t.Join? && Deep(t.left,d-1) && Deep(t.right,d-1))
  }

  lemma Halves(t: T, h: nat)
    requires Canonical(t) && |Leaves(t)| == Pow(h) && h > 0
    ensures t.Join? && Canonical(t.left) && Canonical(t.right)
    ensures |Leaves(t.left)| == Pow(h-1) && |Leaves(t.right)| == Pow(h-1)
  {
    assert |Leaves(t)| == 2*Pow(h-1);
    assert t.Join?;
    assert Power(Pow(h));
    Gap(|Leaves(t.left)|,Pow(h));
  }

  lemma DeepEnough(t: T, d: nat, h: nat)
    requires Canonical(t) && |Leaves(t)| == Pow(h) && d <= h
    ensures Deep(t,d)
    decreases d
  {
    if d > 0 {
      Halves(t,h);
      DeepEnough(t.left,d-1,h-1);
      DeepEnough(t.right,d-1,h-1);
    }
  }

  ghost function Row(m: Mode, t: T, d: nat): seq<CV>
    requires Deep(t,d)
    ensures |Row(m,t,d)| == Pow(d)
    decreases d
  {
    if d == 0 then [ValueOf(m,t)] else Row(m,t.left,d-1)+Row(m,t.right,d-1)
  }

  ghost function Pairs(m: Mode, row: seq<CV>): seq<CV>
    requires |row| % 2 == 0
    ensures |Pairs(m,row)| == |row|/2
    decreases |row|
  {
    if row == [] then [] else
      [Chain(m.compress,Parent(m,row[0],row[1]))] + Pairs(m,row[2..])
  }

  lemma Distribute(m: Mode, a: seq<CV>, b: seq<CV>)
    requires |a| % 2 == 0 && |b| % 2 == 0
    ensures Pairs(m,a+b) == Pairs(m,a)+Pairs(m,b)
    decreases |a|
  {
    if a != [] {
      assert (a+b)[0] == a[0] && (a+b)[1] == a[1];
      assert (a+b)[2..] == a[2..]+b;
      Distribute(m,a[2..],b);
    } else { assert a+b == b; }
  }

  // Includes a merge between previously merged batches. Every parent
  // consumes the same two neighbors as in the balanced binary tree.
  lemma Reduce(m: Mode, t: T, d: nat)
    requires Deep(t,d+1)
    ensures Deep(t,d)
    ensures Pairs(m,Row(m,t,d+1)) == Row(m,t,d)
    decreases d
  {
    var a := Row(m,t.left,d);
    var b := Row(m,t.right,d);
    if d == 0 {
      assert (a+b)[..2] == [ValueOf(m,t.left),ValueOf(m,t.right)];
      assert (a+b)[2..] == [];
      assert Pairs(m,a+b) == [ValueOf(m,t)];
    } else {
      assert Pow(d) == 2*Pow(d-1);
      Distribute(m,a,b);
      Reduce(m,t.left,d-1);
      Reduce(m,t.right,d-1);
    }
  }

  ghost function Collapse(m: Mode, row: seq<CV>, d: nat): Node
    requires d > 0 && |row| == Pow(d)
    decreases d
  {
    if d == 1 then Parent(m,row[0],row[1]) else Collapse(m,Pairs(m,row),d-1)
  }

  lemma CollapseCorrect(m: Mode, t: T, d: nat)
    requires d > 0 && Deep(t,d)
    ensures Collapse(m,Row(m,t,d),d) == Eval(m,t)
    decreases d
  {
    if d > 1 {
      Reduce(m,t,d-1);
      CollapseCorrect(m,t,d-1);
    } else {
      assert t.Join?;
      assert Row(m,t,d) == [ValueOf(m,t.left),ValueOf(m,t.right)];
    }
  }

  ghost function MapLeaves(m: Mode, leaves: seq<Chunk>): seq<CV> {
    seq(|leaves|, i requires 0 <= i < |leaves| => ValueOf(m,Leaf(leaves[i])))
  }

  lemma MapAppend(m: Mode, a: seq<Chunk>, b: seq<Chunk>)
    ensures MapLeaves(m,a+b) == MapLeaves(m,a)+MapLeaves(m,b)
  {
    var xs := MapLeaves(m,a)+MapLeaves(m,b);
    forall i | 0 <= i < |xs|
      ensures xs[i] == MapLeaves(m,a+b)[i]
    {
      if i < |a| { assert (a+b)[i] == a[i]; }
      else { assert (a+b)[i] == b[i-|a|]; }
    }
  }

  lemma Load(m: Mode, t: T, d: nat)
    requires Canonical(t) && |Leaves(t)| == Pow(d)
    ensures Deep(t,d) && Row(m,t,d) == MapLeaves(m,Leaves(t))
    decreases d
  {
    if d == 0 {
      assert t.Leaf?;
      assert MapLeaves(m,[t.x])[0] == ValueOf(m,t);
      assert MapLeaves(m,[t.x]) == [ValueOf(m,t)];
    } else {
      Halves(t,d);
      Load(m,t.left,d-1);
      Load(m,t.right,d-1);
      MapAppend(m,Leaves(t.left),Leaves(t.right));
    }
  }
}
