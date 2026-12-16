import FormLang.Stage2.ProofUnpack
import FormLang.Stage2.LinuxMetadataInput

/-! Standalone metadata adapter. Construct `ReadEnv` from raw packets, not
from supplied successful opens, descriptor identities or RET snapshots.
At every actual request the path stat, open and descriptor stat follow
`LinuxMetadata.ReadStart` including the short-circuits and mismatch close.
We still trust path packing/binding, the stat unpack/caller gaps of
`LinuxMetadata`, stable contents at offset zero, Linux memory effects and
`ReadEnv.Mappings` for payload commands only. -/
namespace FormLang.Stage2.ProofInbox.Metadata
open Backend.X64 (XSt)
open LinuxMetadata (Site Input Ran Returned Reader ReadStart InputTrace)
open LinuxFile (Reply)

/- Recover the unique command result constructively. This projection only
uses `LinuxPort.tick`/`resume` and the existing proof of a 16-step trace. -/
private def replay : Nat → Nat → XSt → List (LinuxPort.Call × XSt) → Option XSt
  | 0, _, x, _ => some x
  | n+1, pc, x, events => do
    let (op,len) ← LinuxPort.fetch pc
    match LinuxPort.tick op (pc+len) x with
    | some (next,y) => replay n next y events
    | none => match op,events with
      | .syscall, (_,r) :: tail => replay n (pc+len) (LinuxPort.resume x r) tail
      | _,_ => none

private theorem replay_steps {pc x stop z events n} (t : LinuxPort.Steps pc x stop z events n) :
    replay n pc x events = some z := by
  induction t with
  | refl => rfl
  | step fetch tick _ ih => simp only [replay,fetch,Option.bind_eq_bind,Option.bind_some,tick,ih]
  | syscall fetch _ ih => simp only [replay,fetch,Option.bind_eq_bind,Option.bind_some,LinuxPort.tick,ih]

private def post (x : LinuxMetadata.Cursor) (k : Site) (r : Reply) : XSt :=
  (replay 16 0x180 (LinuxMetadata.prepare x.frame x.x k)
    [(LinuxMetadata.call (LinuxPort.word x.frame x.x) k,r.x)]).getD r.x

private theorem post_eq {x k r z} (step : Ran x k r z) : post x k r = z.x := by
  rw [post,replay_steps step.1]; rfl

private def returned (x : LinuxMetadata.Cursor) (k : Site) (r : Reply) : Returned r :=
  ⟨post x k r,by
    obtain ⟨z,step,_⟩ := LinuxMetadata.run x k r
    rw [post_eq step]; exact z.hit⟩

private theorem returned_eq {x k r z} (step : Ran x k r z) : z = returned x k r := by
  cases z
  simp only [returned,post_eq step]

/-- The pathname and follow bit interpret this packet at command entry.
Unused fields after a failure need not encode successful replies. -/
structure Packet where
  x : LinuxMetadata.Cursor
  input : Input
  body : Artifact.Bytes

namespace Packet

/-- What can be checked without the caller's varying destination and
limit. `selected` below puts back the actual `files.form` test order. -/
def passed (s : Packet) : Bool :=
  let i := s.input
  LinuxMetadata.regular (i.path.reply.x.r 0) i.path.raw && decide (i.opened.x.r 0 ≤ 2147483647) &&
    LinuxMetadata.matchesFile i.path.raw (i.file.reply.x.r 0) i.file.raw

/-- Only raw stats and return registers, independent of the RET projection
and varying caller cursor. No bound on the size has yet been imposed. -/
def ready (s : Packet) : Prop :=
  s.passed ∧ s.input.r.x.r 0 < 2^64 - 4095 ∧ s.input.r.x.r 0 = s.input.path.raw.size ∧
    s.input.c.x.r 0 = 0

/-- The read starts immediately after the actual descriptor stat and the
metadata mode-unpack gap. Only used on a passing preflight. -/
def reader (s : Packet) (follow : Bool) : Reader :=
  let i := s.input
  let u := returned s.x (.input follow) i.path.reply
  let f := returned (i.path.next u) (.openRead follow) i.opened
  let z := returned f.next (.descriptor f.value) i.file.reply
  ⟨⟨i.opened.x.r 0,i.path.raw.size,⟨i.path.raw.size,i.path.raw.size / 8⟩⟩,i.file.next z⟩

def port (s : Packet) (follow : Bool) : ReadPort :=
  let i := s.input
  let start := (s.reader follow).start
  ⟨i.path.raw.id,i.file.raw.id,i.path.raw.size,s.body,i.opened.x.r 0,start.frame,start.x,
    i.r,i.c,i.before,i.after⟩

variable {s : Packet} {follow : Bool} {d m : Nat}

private theorem start_eq {missing a}
    (step : ReadStart s.x s.input ⟨follow,d,m,1⟩ missing (some a)) :
    a.start = (s.reader follow).start := by
  unfold ReadStart at step
  split at step
  · obtain ⟨u,path,_,rest⟩ := step
    split at rest <;> try contradiction
    obtain ⟨f,opened,rest⟩ := rest
    split at rest <;> try contradiction
    obtain ⟨z,stat,tail⟩ := rest
    split at tail
    · cases Option.some.inj tail
      rw [returned_eq stat,returned_eq opened,returned_eq path]; rfl
    · cases tail.2
  · cases step.2

private theorem selected (s : Packet) (follow : Bool) (lo : 100000 ≤ d) (hi : d < 10000000)
    (room : d + m ≤ 10000000) (cap : m ≤ 8388608) :
    s.input.selected ⟨follow,d,m,1⟩ = if s.passed ∧ s.input.path.raw.size ≤ m then
      some (s.reader follow).toSelection else none := by
  have ok : (LinuxMetadata.Request.mk follow d m 1).valid = true :=
    decide_eq_true ⟨cap,.inl rfl⟩
  rw [Input.selected,ite_eq_left ok]
  by_cases size : s.input.path.raw.size ≤ m
  · have span : HostPacking.measure d s.input.path.raw.size 1 =
        some ⟨s.input.path.raw.size,s.input.path.raw.size / 8⟩ :=
      HostPacking.measure_exact.mpr ⟨by omega,.inl rfl,lo,hi,by dsimp; omega,by simp,rfl⟩
    simp only [LinuxMetadata.window,size,decide_true,Bool.and_true,span,passed,
      Bool.and_eq_true,decide_eq_true_eq,and_true]
    by_cases reg : LinuxMetadata.regular (s.input.path.reply.x.r 0) s.input.path.raw = true
    · by_cases fd : s.input.opened.x.r 0 ≤ 2147483647
      · simp only [reg,Option.bind_some,ite_true,true_and,fd,ite_eq_right (Nat.not_lt.mpr fd)]
        rfl
      · simp [reg,fd,Nat.lt_of_not_ge fd]
    · simp [reg]
  · simp [LinuxMetadata.window,size]

/-- Restore measurement at precisely this request. No fetch of a reader
is needed to establish a rejected metadata/size path. -/
private theorem start (s : Packet) (follow : Bool) (lo : 100000 ≤ d) (hi : d < 10000000)
    (room : d + m ≤ 10000000) (cap : m ≤ 8388608) :
    ∃ missing, ReadStart s.x s.input ⟨follow,d,m,1⟩ missing
      (if s.passed ∧ s.input.path.raw.size ≤ m then some (s.reader follow) else none) := by
  obtain ⟨missing,next,trace⟩ := LinuxMetadata.readStart_run s.x s.input ⟨follow,d,m,1⟩
  have eq := trace.exact.2
  rw [selected s follow lo hi room cap] at eq
  refine ⟨missing,?_⟩
  split <;> rename_i pass
  · rw [ite_eq_left pass] at eq
    obtain ⟨a,rfl,sel⟩ := Option.map_eq_some_iff.mp eq
    have same : a = s.reader follow := by
      have cursor := start_eq trace
      cases a; dsimp only at sel cursor
      rw [sel,cursor]
    rw [← same]; exact trace
  · rw [ite_eq_right pass] at eq
    cases next with
    | none => exact trace
    | some => contradiction

end Packet

/-- The root caller may select either mode. Every sibling uses NOFOLLOW. -/
structure Inputs where
  path : Path
  followRoot : Bool
  packet : Path → Packet

namespace Inputs

def follow (e : Inputs) (q : Path) := e.followRoot && q == e.path

def request (e : Inputs) (q : Path) (d m : Nat) : LinuxMetadata.Request := ⟨e.follow q,d,m,1⟩

def env (e : Inputs) : ReadEnv := fun q =>
  if (e.packet q).passed then some ((e.packet q).port (e.follow q)) else none

/-- Linux obligations on the raw snapshots, not FD validity, a successful
return, the descriptor identity test, or a computed read result. -/
structure Effects (p : ReadPort) : Prop where
  word : p.r.x.r 0 < 2^64
  count : p.err = none → p.r.x.r 0 ≤ p.size
  copied : p.err = none → (p.before.octets p.r.x (p.size / 8)).take (p.r.x.r 0) =
    p.contents.take (p.r.x.r 0)
  kept : p.err = none → p.c.x.r 0 = 0 → p.after.words p.c.x (p.size / 8) =
    p.before.words p.r.x (p.size / 8)

structure Honest (e : Inputs) (world : Directory) : Prop where
  stable : ∀ q, (e.packet q).passed → world q = some (e.packet q).body ∧
    (e.packet q).body.length = (e.packet q).input.file.raw.size
  replies : ∀ ⦃q d m⦄, ReadCall (observations e.env) e.path q d m → (e.packet q).passed →
    (e.packet q).input.path.raw.size ≤ m → Effects ((e.packet q).port (e.follow q))

variable {e : Inputs} {world : Directory} {q : Path} {d m : Nat} {p : ReadPort}

private theorem opened (hit : e.env q = some p) :
    (e.packet q).passed ∧ p = (e.packet q).port (e.follow q) := by
  unfold env at hit
  split at hit <;> try contradiction
  exact ⟨by assumption,(Option.some.inj hit).symm⟩

theorem Honest.read (h : e.Honest world) : ReadEnv.Honest e.env world e.path := by
  constructor
  · intro q p hit
    obtain ⟨pass,rfl⟩ := opened hit
    obtain ⟨entry,body⟩ := h.stable q pass
    simp only [Packet.passed,LinuxMetadata.matchesFile,Bool.and_eq_true,
      LinuxMetadata.identical_iff,beq_iff_eq] at pass
    exact ⟨entry,pass.2.1.2,body.trans pass.2.2⟩
  · intro q d m p call hit fits
    obtain ⟨pass,rfl⟩ := opened hit
    have os := h.replies call pass fits
    simp only [Packet.passed,Bool.and_eq_true,decide_eq_true_eq] at pass
    refine ⟨pass.1.2,?_,os.word,os.count,os.copied,os.kept⟩
    dsimp only [Packet.port]
    exact ((e.packet q).reader (e.follow q)).start.hit

private theorem root_mem {obs path r files} (h : ReadRounds obs path r files) :
    r.Valid path ∧ Artifact.codes r.stem ∈ ProofImports.stems files := by
  induction h with
  | first first => exact ⟨first.valid,.head _⟩
  | retry _ _ ih => exact ⟨ih.1,by simp [ProofImports.stems] at *; exact .inl ih.2⟩

/-- In particular no failing sibling request can reuse the root's follow
permission. This uses freshness of the actual batch even before resolution. -/
theorem request_follow (call : ReadCall (observations e.env) e.path q d m) :
    (e.request q d m).follow = if d = 3500000 then e.followRoot else false := by
  cases call with
  | root => simp [request,follow]
  | @next r files before name after s rounds asked _ _ guard =>
    obtain ⟨valid,mem⟩ := root_mem rounds
    obtain ⟨id,fresh⟩ := (ProofImports.run_batch asked).2.2.2 name
      (List.mem_append_right before (.head _))
    have ne : sibling r.dir name ≠ e.path := by
      intro eq
      rw [valid.raw,sibling] at eq
      have same := List.append_cancel_right (List.append_cancel_left eq)
      rw [← identifier_codes id,same] at fresh
      exact fresh mem
    have hi := (guards_iff.mp guard).2.2.2
    simp [request,follow,ne,show data s name ≠ 3500000 by omega]

/-- At any selected port the metadata preflight produces exactly the
reader used for *this* execution. The same `u` and `y` discharge the
`InputTrace` read/close, including failed read and close guards. -/
theorem trace_of_execution {u y} (call : ReadCall (observations e.env) e.path q d m)
    (hit : e.env q = some p) (ran : p.Execution d m u y) :
    let s := e.packet q
    InputTrace s.x s.input (e.request q d m) false (some (s.reader (e.follow q),u)) (p.result u y) := by
  obtain ⟨pass,rfl⟩ := opened hit
  obtain ⟨lo,hi,room,cap⟩ := call.bounds
  obtain ⟨missing,start⟩ := (e.packet q).start (e.follow q) lo hi room cap
  rw [ite_eq_left ⟨pass,ran.within⟩] at start
  have no : missing = false := by
    cases missing with
    | false => rfl
    | true =>
      have enoent := (start.exact.1.mp rfl).2
      simp [Packet.passed,LinuxMetadata.regular,enoent] at pass
  rw [no] at start
  refine ⟨start,y,?_,?_⟩
  · simpa only [Packet.port,Packet.reader] using ran.steps
  · simp only [ReadPort.result,Packet.port,Packet.reader,request]

private theorem input_trace (h : ReadEnv.Honest e.env world e.path)
    (call : ReadCall (observations e.env) e.path q d m) :
    ∃ missing reached, InputTrace (e.packet q).x (e.packet q).input (e.request q d m) missing reached
      ((observations e.env q).bind (HostFile.read d m 1)) := by
  by_cases selected : (e.packet q).passed ∧ (e.packet q).input.path.raw.size ≤ m
  · have hit : e.env q = some ((e.packet q).port (e.follow q)) := by
      rw [env,ite_eq_left selected.1]
    obtain ⟨u,y,ran,_⟩ := h.command call hit selected.2
    have t := trace_of_execution call hit ran
    rw [ran.refines] at t
    rw [observations,hit,Option.bind_some]
    exact ⟨false,_,t⟩
  obtain ⟨lo,hi,room,cap⟩ := call.bounds
  obtain ⟨missing,start⟩ := (e.packet q).start (e.follow q) lo hi room cap
  rw [ite_eq_right selected] at start
  refine ⟨missing,none,start,?_⟩
  apply Option.eq_none_iff_forall_ne_some.mpr
  intro xs got
  obtain ⟨o,found,result⟩ := Option.bind_eq_some_iff.mp got
  obtain ⟨p,hit,report⟩ := Option.bind_eq_some_iff.mp found
  unfold ReadPort.report at report
  split at report <;> try contradiction
  cases report
  obtain ⟨pass,rfl⟩ := opened hit
  exact selected ⟨pass,(HostFile.read_exact result).2.2.1⟩

/-- A trace on every authorized lookup, not only those that reach a
descriptor. A failed first lookup is distinguished from later failure. -/
structure Exact (file : Artifact.Bytes) (e : Inputs) (world : Directory) : Prop
    extends ReadEnv.UnpackExact file e.env world e.path where
  metadata : ∀ ⦃q d m⦄, ReadCall (observations e.env) e.path q d m →
    let s := e.packet q
    ∃ missing reached, InputTrace s.x s.input (e.request q d m) missing reached
        ((observations e.env q).bind (HostFile.read d m 1)) ∧
      (missing = true ↔ s.input.path.reply.x.r 0 = 18446744073709551614) ∧
      (reached.isSome = true ↔ s.passed ∧ s.input.path.raw.size ≤ m)

variable {file : Artifact.Bytes}

/-- No `ReadEnv`, accepted stat, port entry, trace or file list is an
input. All command-6 obligations are inherited from `ReadEnv.unpack_exact`. -/
theorem unpack_exact (seed : LinuxSeed.verify file = true) (h : e.Honest world)
    (maps : ReadEnv.Mappings e.env e.path) : Exact file e world := by
  refine ⟨ReadEnv.unpack_exact seed h.read maps,?_⟩
  intro q d m call
  obtain ⟨missing,reached,t⟩ := input_trace h.read call
  obtain ⟨lo,hi,room,cap⟩ := call.bounds
  have valid : (e.request q d m).valid = true := decide_eq_true ⟨cap,.inl rfl⟩
  refine ⟨missing,reached,t,t.missing_iff.1.trans (and_iff_right valid),?_⟩
  have eq := t.1.exact.2
  rw [request,Packet.selected _ _ lo hi room cap] at eq
  have reached_eq := congrArg Option.isSome eq
  simp only [Option.isSome_map] at reached_eq
  rw [reached_eq]
  split
  · exact iff_of_true rfl (by assumption)
  · exact iff_of_false (by decide) (by assumption)

theorem available_iff (e : Inputs) (q : Path) :
    ReadEnv.Available e.env q ↔ (e.packet q).ready := by
  have err : ((e.packet q).port (e.follow q)).err = none ↔
      (e.packet q).input.r.x.r 0 < 2^64 - 4095 := by
    unfold ReadPort.err
    split
    · rename_i bad
      exact iff_of_false (Option.some_ne_none _) (Nat.not_lt.mpr bad)
    · rename_i ok
      exact iff_of_true rfl (Nat.lt_of_not_ge ok)
  constructor
  · rintro ⟨p,hit,ok,count,closed⟩
    obtain ⟨pass,rfl⟩ := opened hit
    exact ⟨pass,err.mp ok,count,closed⟩
  · rintro ⟨pass,ok,count,closed⟩
    exact ⟨(e.packet q).port (e.follow q),by rw [env,ite_eq_left pass],err.mpr ok,count,closed⟩

/-- All positions and measured physical witnesses follow from the ideal
resolution and raw metadata and syscall replies on exactly its closure. -/
theorem Exact.load_iff {files} (a : Exact file e world) :
    (load (observations e.env) e.path = some files ∧
      ∃ r, ReadEnv.UnpackedClosure file e.env world e.path files r) ↔
    load (regular world) e.path = some files ∧
      ∀ r, Root.Valid e.path r → ∀ name, Reachable world r name →
        (e.packet (sibling r.dir name)).ready := by
  rw [a.toUnpackExact.load_iff]
  simp only [ReadEnv.Ready,available_iff]

/-- Apply to `UnpackedClosure.position` or `.root_at`. The read starts
at the returned metadata cursor. Its `u` is the same one in `Unpacked`,
and the trace output is the measured command-6 RAM, not another list. -/
theorem linked {src} (t : ReadEnv.MappedTransport file e.env world e.path q d m src) :
    let s := e.packet q
    ∃ p g u y z, ReadEnv.UnpackCall e.env e.path q d m p ∧ p.Unpacked file d m g u y z ∧
      InputTrace s.x s.input (e.request q d m) false (some (s.reader (e.follow q),u))
        (some (LinuxPack.ramWords g.layout z d p.size)) ∧
      world q = some p.contents ∧ LinuxPack.ramWords g.layout z d p.size = src := by
  obtain ⟨p,g,u,y,z,call,run,entry,ram,_⟩ := t
  have trace := trace_of_execution call.call call.opened run.read
  rw [run.result] at trace
  exact ⟨p,g,u,y,z,call,run,trace,entry,ram⟩

/-- A rejected lookup, mode, open, identity, size or measurement leaves
no input payload call, even when earlier requests already succeeded. -/
theorem Exact.reject_preflight (a : Exact file e world)
    (call : ReadCall (observations e.env) e.path q d m)
    (bad : ¬ ((e.packet q).passed ∧ (e.packet q).input.path.raw.size ≤ m)) :
    load (observations e.env) e.path = none ∧ ¬ (∃ p, ReadEnv.UnpackCall e.env e.path q d m p) ∧
      ∃ missing, InputTrace (e.packet q).x (e.packet q).input (e.request q d m) missing none none := by
  have no : ¬ ∃ p, ReadEnv.UnpackCall e.env e.path q d m p := by
    rintro ⟨p,issue⟩
    obtain ⟨pass,rfl⟩ := opened issue.opened
    exact bad ⟨pass,issue.within⟩
  refine ⟨?_,no,?_⟩
  · apply Option.eq_none_iff_forall_ne_some.mpr
    intro files loaded
    obtain ⟨_,c⟩ := a.toUnpackExact.closure loaded
    exact no ((c.issued q d m).mpr ((c.called q d m).mp call))
  · obtain ⟨missing,reached,trace,_,eq⟩ := a.metadata call
    cases reached with
    | some => exact (bad (eq.mp rfl)).elim
    | none => exact ⟨missing,trace.1,rfl⟩

end Inputs
end FormLang.Stage2.ProofInbox.Metadata
