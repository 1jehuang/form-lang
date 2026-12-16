import FormLang.Stage2.ProofAcquiredLaunch

/-! Failures of input acquisition prevent scalar dispatch even with stale
RAM and evidence from a different run. This is a statement about `attempt`
and the whole publication directory. It does not undo earlier input calls
or assert that a rejected read preserved the private buffer. -/
namespace FormLang.Stage2.ProofGate
open Artifact (Bytes codes)
open ProofInbox

variable {seed : Bytes} {e : Metadata.Inputs} {world : Directory}
  {q : Path} {d m : Nat}

structure Blocked (seed : Bytes) (e : Metadata.Inputs) : Prop where
  stopped : launch seed (observations e.env) e.path = none
  denied : ∀ t bs, receipt seed (observations e.env) e.path t bs ≠ true
  unchanged : ∀ cells t dir req, attempt seed (observations e.env) e.path cells t dir req = (false,dir)

theorem blocked (stop : launch seed (observations e.env) e.path = none) : Blocked seed e := by
  have deny : ∀ t bs, receipt seed (observations e.env) e.path t bs ≠ true := by
    intro t bs pass
    obtain ⟨_,_,started,_⟩ := receipt_launch pass
    cases stop.symm.trans started
  exact ⟨stop,deny,fun cells t dir req => (no_launch stop cells).denied t dir req (deny t)⟩

theorem Blocked.of_load (failed : load (observations e.env) e.path = none) : Blocked seed e := by
  apply blocked
  apply Option.eq_none_iff_forall_ne_some.mpr
  rintro ⟨_,_⟩ started
  cases failed.symm.trans (launch_iff.mp started).2.1

/-- Includes seed rejection, path and resolution failure, failed planning
and failed selection. Neither compiler coverage nor compiler entry is needed. -/
theorem blocked_iff (h : e.Honest world) (maps : ReadEnv.Mappings e.env e.path) :
    Blocked seed e ↔ launch seed (regular world) e.path = none ∨ ¬ PacketsReady e world := by
  constructor
  · intro b
    cases ideal : launch seed (regular world) e.path with
    | none => exact .inl rfl
    | some job =>
      obtain ⟨_,_⟩ := job
      obtain ⟨verified,loaded,choice⟩ := launch_iff.mp ideal
      refine .inr fun ready => ?_
      cases b.stopped.symm.trans ((acquire_iff h maps).mpr ⟨verified,loaded,ready,choice⟩)
  · intro bad
    apply blocked
    apply Option.eq_none_iff_forall_ne_some.mpr
    rintro ⟨_,_⟩ started
    have a := acquire h maps started
    rcases bad with stop | unavailable
    · cases stop.symm.trans (launch_iff.mpr ⟨a.verified,a.ideal,a.selection⟩)
    · exact unavailable a.ready

/-- The failure occurs before the payload unpack at this particular site. -/
structure Skipped (seed : Bytes) (e : Metadata.Inputs) (q : Path) (d m : Nat) : Prop
    extends Blocked seed e where
  failed : load (observations e.env) e.path = none
  skipped : ¬ ∃ p, ReadEnv.UnpackCall e.env e.path q d m p

theorem reject_preflight (verified : LinuxSeed.verify seed = true) (h : e.Honest world)
    (maps : ReadEnv.Mappings e.env e.path) (call : ReadCall (observations e.env) e.path q d m)
    (bad : ¬ ((e.packet q).passed ∧ (e.packet q).input.path.raw.size ≤ m)) :
    Skipped seed e q d m ∧ ∃ missing,
      LinuxMetadata.InputTrace (e.packet q).x (e.packet q).input (e.request q d m) missing none none ∧
      (missing = true ↔ (e.packet q).input.path.reply.x.r 0 = 18446744073709551614) := by
  obtain ⟨failed,no,missing,trace⟩ := (Metadata.Inputs.unpack_exact verified h maps).reject_preflight call bad
  have valid : (e.request q d m).valid = true := decide_eq_true ⟨call.bounds.2.2.2,.inl rfl⟩
  exact ⟨⟨.of_load failed,failed,no⟩,missing,trace,trace.missing_iff.1.trans (and_iff_right valid)⟩

private theorem opened (pass : (e.packet q).passed) :
    e.env q = some ((e.packet q).port (e.follow q)) := by
  rw [Metadata.Inputs.env,ite_eq_left pass]

private theorem skipped {p} (hit : e.env q = some p) (no : ¬ ReadEnv.UnpackCall e.env e.path q d m p) :
    ¬ ∃ port, ReadEnv.UnpackCall e.env e.path q d m port := by
  rintro ⟨_,issue⟩
  cases Option.some.inj (hit.symm.trans issue.opened)
  exact no issue

/-- A read errno, short transfer or failed close after preflight still
executes both commands. The original trace has no delivered cells. -/
theorem reject_transfer (verified : LinuxSeed.verify seed = true) (h : e.Honest world)
    (maps : ReadEnv.Mappings e.env e.path) (call : ReadCall (observations e.env) e.path q d m)
    (pass : (e.packet q).passed) (fits : (e.packet q).input.path.raw.size ≤ m)
    (bad : let i := (e.packet q).input
      2^64 - 4095 ≤ i.r.x.r 0 ∨ i.r.x.r 0 < i.path.raw.size ∨ i.c.x.r 0 ≠ 0) :
    let s := e.packet q
    let p := s.port (e.follow q)
    Skipped seed e q d m ∧ source (observations e.env) q d m = none ∧
      ∃ u y, p.Execution d m u y ∧ p.result u y = none ∧
        LinuxMetadata.InputTrace s.x s.input (e.request q d m) false (some (s.reader (e.follow q),u)) none := by
  have a := Metadata.Inputs.unpack_exact verified h maps
  have hit := opened pass
  obtain ⟨failed,no,read⟩ := a.toUnpackExact.reject_return call hit (by
    rcases bad with errno | other
    · left
      unfold ReadPort.err
      split
      · exact Option.some_ne_none _
      · rename_i ok; exact (ok errno).elim
    · exact .inr other)
  obtain ⟨u,y,run,rejected,empty⟩ := read fits
  have trace := Metadata.Inputs.trace_of_execution call hit run
  rw [rejected] at trace
  exact ⟨⟨.of_load failed,failed,skipped hit no⟩,empty,u,y,run,rejected,trace⟩

/-- Even a successful read of zero bytes skips the payload command and
fails the resolver's separate nonempty check. -/
theorem reject_empty (verified : LinuxSeed.verify seed = true) (h : e.Honest world)
    (maps : ReadEnv.Mappings e.env e.path) (call : ReadCall (observations e.env) e.path q d m)
    (pass : (e.packet q).passed) (zero : (e.packet q).input.path.raw.size = 0) :
    let s := e.packet q
    let p := s.port (e.follow q)
    Skipped seed e q d m ∧ source (observations e.env) q d m = none ∧
      ∃ u y, p.Execution d m u y ∧
        LinuxMetadata.InputTrace s.x s.input (e.request q d m) false (some (s.reader (e.follow q),u))
          (if s.input.r.x.r 0 = 0 ∧ s.input.c.x.r 0 = 0 then some [] else none) := by
  have a := Metadata.Inputs.unpack_exact verified h maps
  have hit := opened pass
  obtain ⟨failed,no,empty,u,y,run,result⟩ := a.toUnpackExact.empty call hit zero
  have trace := Metadata.Inputs.trace_of_execution call hit run
  rw [result,show ((e.packet q).port (e.follow q)).size = 0 from zero] at trace
  exact ⟨⟨.of_load failed,failed,skipped hit no⟩,empty,u,y,run,trace⟩

/-- NUL is *not* a preflight failure or truncation. Every byte is read,
closed and unpacked from the verified image before the resolver rejects. -/
theorem reject_nul (verified : LinuxSeed.verify seed = true) (h : e.Honest world)
    (maps : ReadEnv.Mappings e.env e.path) (call : ReadCall (observations e.env) e.path q d m)
    (ready : (e.packet q).ready) (fits : (e.packet q).input.path.raw.size ≤ m)
    (nul : 0 ∈ (e.packet q).body) :
    Blocked seed e ∧ load (observations e.env) e.path = none ∧
      source (observations e.env) q d m = none ∧ InputPayload seed e world q d m (codes (e.packet q).body) := by
  have a := Metadata.Inputs.unpack_exact verified h maps
  have hit := opened ready.1
  have issue : ReadEnv.UnpackCall e.env e.path q d m ((e.packet q).port (e.follow q)) := by
    refine ⟨call,hit,fits,ready.2.2.1,ready.2.2.2,fun zero => ?_⟩
    have len : (e.packet q).body.length = 0 := (h.read.opened hit).2.stable.trans zero
    exact Nat.ne_of_gt (List.length_pos_of_mem nul) len
  have payload := InputPayload.reached a issue
  have bad := payload.source
  have zero : 0 ∈ codes (e.packet q).body := List.mem_map_of_mem (f := UInt8.toNat) nul
  rw [ite_eq_left zero] at bad
  have failed : load (observations e.env) e.path = none := by
    apply Option.eq_none_iff_forall_ne_some.mpr
    intro files loaded
    obtain ⟨_,c⟩ := a.toUnpackExact.closure loaded
    obtain ⟨prior,f,later,pos,rfl,site⟩ := (c.called q d m).mp call
    have t := c.position prior f later pos
    dsimp only at t
    rw [←site] at t
    obtain ⟨_,_,_,_,_,_,_,_,_,ok⟩ := t
    cases bad.symm.trans ok
  exact ⟨.of_load failed,failed,bad,payload⟩

end FormLang.Stage2.ProofGate
