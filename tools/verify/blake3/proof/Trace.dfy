include "Api.dfy"

// A client may take snapshots, continue writing, reset, and import several
// aligned subtrees. Describe legal calls solely in terms of the input
// transcript. The reference has no stack or incremental hasher state.
module Trace {
  import opened Tree
  import opened Reference
  import opened Storage
  import opened State
  import Api
  import Schedule
  import Subtree
  import OneShot
  import Output
  import Wire

  datatype Call = Write(bytes: Bytes) | Attach(group: Bytes, shift: nat) | Read(length: nat) | Restart
  datatype Input = Input(data: Bytes, pending: bool)
  datatype Answer = Answer(digest: CV, extended: Bytes)

  ghost function Next(p: Input, a: Call): Input {
    match a
    case Write(b) => Input(p.data+b,p.pending && b == [])
    case Attach(b,s) => Input(p.data+b,true)
    case Read(n) => p
    case Restart => Input([],false)
  }

  ghost function Current(calls: seq<Call>): Input
    decreases |calls|
  {
    if calls == [] then Input([],false) else
      var i := |calls|-1;
      Next(Current(calls[..i]),calls[i])
  }

  ghost predicate Allowed(p: Input, a: Call) {
    match a
    case Write(b) => |p.data|+|b| < Limit
    case Attach(b,s) =>
      (p.pending || p.data == []) && s < 54 && |b| == 1024*Pow(s) &&
      |p.data| % 1024 == 0 && (|p.data|/1024) % Pow(s) == 0 &&
      |p.data|/1024 < MaxChunks-Pow(s)
    case Read(n) => !p.pending && n < 0x8000000000000000
    case Restart => true
  }

  ghost predicate Legal(calls: seq<Call>)
    decreases |calls|
  {
    calls == [] ||
      (var i := |calls|-1;
       Legal(calls[..i]) && Allowed(Current(calls[..i]),calls[i]))
  }

  lemma EmptyCalls()
    ensures Legal([]) && Current([]) == Input([],false)
  {}

  lemma AppendCall(calls: seq<Call>, a: Call)
    ensures Legal(calls+[a]) == (Legal(calls) && Allowed(Current(calls),a))
    ensures Current(calls+[a]) == Next(Current(calls),a)
  {
    assert (calls+[a])[..|calls|] == calls;
    assert (calls+[a])[|calls|] == a;
  }

  // Non-vacuity of the import protocol. Repeated aligned imports are
  // legal. An empty write is insufficient to make a read legal, a
  // nonempty one is sufficient, and restart permits reading immediately.
  lemma {:fuel Legal,0,0} {:fuel Current,0,0} Protocol(left: Bytes, right: Bytes, tail: Bytes, n: nat)
    requires |left| == 1024 && |right| == 1024 && 0 < |tail| < Limit-2048
    requires n < 0x8000000000000000
    ensures Legal([Attach(left,0),Attach(right,0),Write([]),Write(tail),Read(n),Read(32),Restart,Read(n)])
    ensures !Legal([Attach(left,0),Attach(right,0),Write([]),Read(n)])
  {
    Capacity();
    EmptyCalls();
    var a := Attach(left,0);
    var b := Attach(right,0);
    AppendCall([],a);
    assert []+[a] == [a];
    AppendCall([a],b);
    var pair := [a]+[b];
    AppendCall(pair,Write([]));
    var pending := pair+[Write([])];
    assert Legal(pending) && Current(pending) == Input(left+right,true);
    AppendCall(pending,Read(n));
    assert pending+[Read(n)] == [a,b,Write([]),Read(n)];
    assert !Legal(pending+[Read(n)]);
    AppendCall(pending,Write(tail));
    var ready := pending+[Write(tail)];
    assert Legal(ready) && Current(ready) == Input(left+right+tail,false);
    AppendCall(ready,Read(n));
    var once := ready+[Read(n)];
    AppendCall(once,Read(32));
    var twice := once+[Read(32)];
    AppendCall(twice,Restart);
    var restarted := twice+[Restart];
    AppendCall(restarted,Read(n));
    assert Legal(restarted+[Read(n)]);
    assert restarted+[Read(n)] == [a,b,Write([]),Write(tail),Read(n),Read(32),Restart,Read(n)];
  }

  ghost function Answers(m: Mode, calls: seq<Call>): seq<Answer>
    decreases |calls|
  {
    if calls == [] then [] else
      var i := |calls|-1;
      var prefix := calls[..i];
      var a := calls[i];
      var data := Current(prefix).data;
      var before := Answers(m,prefix);
      if a.Read? then
        before + [Answer(Hash(m,data),Output.Xof(m.compress,Root(m,data),a.length))]
      else before
  }

  ghost predicate Matches(m: Mode, h: S, p: Input) {
    Valid(m,h,p.data) && (if p.pending then Aligned(h) else Ready(m,h,p.data))
  }

  lemma AttachGroup(m: Mode, h: S, p: Input, b: Bytes, s: nat, wasm: bool) returns (out: S)
    requires Matches(m,h,p) && Allowed(p,Attach(b,s))
    ensures Matches(m,out,Next(p,Attach(b,s)))
  {
    if p.data == [] {
      assert 1024*h.chunks + 64*h.blocks + |h.block| == 0;
      assert Aligned(h);
    }
    assert h.chunks == |p.data|/1024;
    assert |b|/1024 == Pow(s) && Power(Pow(s));
    Capacity();
    assert |b| < Limit;
    var cv := Subtree.SubtreeCV(m,b,h.chunks,wasm);
    out := Subtree.Import(m,h,p.data,b,s,cv);
  }

  lemma Snapshot(m: Mode, spec: Mode, h: S, p: Input, n: nat, wasm: bool, keyed: bool)
      returns (answer: Answer)
    requires Matches(m,h,p) && Allowed(p,Read(n)) && Wire.Same(m,spec)
    ensures answer == Answer(Hash(spec,p.data),Output.Xof(spec.compress,Root(spec,p.data),n))
    ensures n >= 32 ==> answer.extended[..32] == answer.digest
  {
    var digest, bytes := Api.Finish(m,h,p.data,n);
    var o := OneShot.Dispatch(m,p.data,wasm,keyed);
    assert Digest(m.compress,o) == digest;
    Wire.Results(m,spec,p.data,n);
    answer := Answer(digest,bytes);
  }

  // Keep the same state across every read. Empty updates cannot make
  // an imported subtree finalizable, while reset permits a fresh digest.
  lemma Run(m: Mode, spec: Mode, calls: seq<Call>, wasm: bool, keyed: bool)
      returns (h: S, results: seq<Answer>)
    requires Legal(calls) && Wire.Same(m,spec)
    ensures Matches(m,h,Current(calls))
    ensures results == Answers(spec,calls)
    decreases |calls|
  {
    if calls == [] {
      Init(m);
      h, results := Empty(m), [];
    } else {
      var i := |calls|-1;
      var prefix := calls[..i];
      var p := Current(prefix);
      var a := calls[i];
      var prev, before := Run(m,spec,prefix,wasm,keyed);
      h, results := prev,before;
      match a {
        case Write(b) =>
          h := Schedule.Update(m,prev,p.data,b,wasm);
          if b == [] { assert h == prev && p.data+b == p.data; }
        case Attach(b,s) =>
          h := AttachGroup(m,prev,p,b,s,wasm);
        case Read(n) =>
          var answer := Snapshot(m,spec,prev,p,n,wasm,keyed);
          results := before+[answer];
        case Restart =>
          h := Api.Reset(m,prev);
      }
      assert Matches(m,h,Next(p,a));
    }
  }

  lemma AllModes(raw: Wire.Raw, f: Compressor, g: Compressor, key: CV, context: Bytes,
      calls: seq<Call>, wasm: bool) returns (plain: seq<Answer>, keyed: seq<Answer>, derived: seq<Answer>)
    requires Legal(calls) && |context| < Limit
    ensures plain == Answers(Api.Plain(Wire.Extend(raw,g)),calls)
    ensures keyed == Answers(Api.Keyed(Wire.Extend(raw,g),key),calls)
    ensures derived == Answers(Api.Derived(Wire.Extend(raw,g),context),calls)
  {
    var c := Wire.Extend(raw,f);
    var d := Wire.Extend(raw,g);
    Wire.Encoding(raw,f,g);
    Wire.Results(Api.Context(c),Api.Context(d),context,32);
    var cv := Api.ContextKey(c,context,wasm);
    var h: S;
    h,plain := Run(Api.Plain(c),Api.Plain(d),calls,wasm,false);
    h,keyed := Run(Api.Keyed(c,key),Api.Keyed(d,key),calls,wasm,true);
    h,derived := Run(Api.Material(c,cv),Api.Derived(d,context),calls,wasm,true);
  }
}
