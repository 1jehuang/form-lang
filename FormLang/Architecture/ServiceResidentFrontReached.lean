import FormLang.Architecture.ServiceResidentFrontMachine
import FormLang.Architecture.ServiceResidentFrontPending
import FormLang.Architecture.ServiceResidentNonceMapped

namespace FormLang.Architecture.ServiceResidentWitnessElf.Nonce
open Backend.X64 ServiceResidentWipe ServiceResident.Raw
open ServicePilotWirePoll (Status)
open ServicePilotLiveDecode (bytes)

variable {ram cpu plan} {x : XSt} {ie : Bool} {st d : Status} {v z : State}

theorem Tracked.size {s : S} (a : Tracked x d s) : (window d 0 (committed s)).length ≤ 8 := by
  rw [window_length]
  have := a.bound
  unfold committed
  split <;> omega

/-- The very same memory and register file that reached RET enter cleanup. -/
private theorem after_rx {p s} (boot : Startup.Run ram cpu plan x) (set : Prime.Setup x p)
    (a : Tracked (Prime.arrive x p) d s) : Reached x ie st d (hand x ie p s) := by
  unfold hand
  split
  · next pc =>
    obtain ⟨sp,ax⟩ := a.ret pc
    have cert := (shutdown boot set a.size a.memory sp ax).2
    rw [pc]
    exact .refusal set a pc (Wiping.beginAt _ cert.toMapped)
  · exact .intake set a

theorem Reached.next (h : Reached x ie st d v) (boot : Startup.Run ram cpu plan x)
    (r : stepAt x ie st d v = some z) : Reached x ie st d z := by
  cases h with
  | @setup n p path =>
    rw [stepAt, Hello.stepAt] at r
    obtain ⟨_,outer,rfl⟩ := Option.map_eq_some_iff.mp r
    obtain ⟨_,one,rfl⟩ := Option.map_eq_some_iff.mp outer
    apply after_setup (n := n+1) boot
    rw [Prime.run_add,path]
    change Prime.run 1 p = _
    rw [Prime.run,one]
    rfl
  | @serial n p u set path =>
    rw [stepAt, Hello.stepAt] at r
    obtain ⟨_,outer,rfl⟩ := Option.map_eq_some_iff.mp r
    obtain ⟨_,one,rfl⟩ := Option.map_eq_some_iff.mp outer
    apply after_tx (n := n+1) boot set
    rw [Hello.run_add,path]
    change Hello.run _ _ 1 u = _
    rw [Hello.run,one]
    rfl
  | scrub set a =>
    rw [stepAt, Hello.stepAt] at r
    obtain ⟨_,outer,rfl⟩ := Option.map_eq_some_iff.mp r
    obtain ⟨_,one,rfl⟩ := Option.map_eq_some_iff.mp outer
    exact .scrub set (a.next one)
  | intake set a =>
    rw [stepAt] at r
    obtain ⟨_,one,rfl⟩ := Option.map_eq_some_iff.mp r
    exact after_rx boot set (a.advance (attached boot set) one)
  | refusal set a pc w =>
    rw [stepAt] at r
    obtain ⟨_,one,rfl⟩ := Option.map_eq_some_iff.mp r
    exact .refusal set a pc (w.next one)

/-- No existence of a completed receipt, readiness, or sufficient fuel premise. -/
theorem reached {n} (boot : Startup.Run ram cpu plan x)
    (path : launch x ie st d n = some v) : Reached x ie st d v := by
  unfold launch at path
  suffices ∀ s, Reached x ie st d s → runAt x ie st d n s = some v → Reached x ie st d v from
    this _ (.setup (n := 0) rfl) path
  clear path
  induction n with
  | zero =>
    intro s h r
    rw [runAt, Option.some.injEq] at r
    exact r ▸ h
  | succ n ih =>
    intro s h r
    rw [runAt] at r
    cases e : stepAt x ie st d s with
    | none => rw [e] at r; contradiction
    | some t =>
      rw [e] at r
      exact ih t (h.next boot e) r

#print axioms Reached.next
#print axioms reached
end FormLang.Architecture.ServiceResidentWitnessElf.Nonce
