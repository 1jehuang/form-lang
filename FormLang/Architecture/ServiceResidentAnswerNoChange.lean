import FormLang.Architecture.ServiceResidentAnswerRun

namespace FormLang.Architecture.ServiceResidentWitnessElf.Answer
open Backend.X64
open Dispatch.Low (touch)
open Gate (S)
open Packet (Code)
open Scrub.Low (byte)
open ServiceResidentPacked (store base write clear)
open Sys.KService (Response)
open Sys.KResident (Entry)

private inductive GuardPC : Nat → Prop where
  | ax : GuardPC 0x11ea01
  | result : GuardPC 0x11ea04
  | dx : GuardPC 0x11ea06
  | badDX : GuardPC 0x11ea09
  | invalid : GuardPC 0x11ea0f
  | joinInvalid : GuardPC 0x11ea14
  | dec : GuardPC 0x11ea5e
  | badAX : GuardPC 0x11ea62
  | bound : GuardPC 0x11ea68
  | large : GuardPC 0x11ea6f
  | copy : GuardPC 0x11ea75
  | ok : GuardPC 0x11ea78
  | joinResult : GuardPC 0x11ea7d
  | reject : GuardPC 0x11e77c
  | clearStart : GuardPC 0x11e80a

private theorem guard_ite (p : Prop) [Decidable p] {a b : Nat} (ha : GuardPC a) (hb : GuardPC b) :
    GuardPC (if p then a else b) := by split <;> assumption

set_option maxRecDepth 4096 in
private theorem guard_step {s u : S} (pc : GuardPC s.pc) (text : Text s.cpu.m.mem)
    (before : s.pc ≠ 0x11e80a) (h : step s = some u) :
    GuardPC u.pc ∧ u.cpu.m.mem = s.cpu.m.mem := by
  obtain ⟨p,x⟩ := s
  change GuardPC p at pc
  change Text x.m.mem at text
  unfold step at h
  split at h
  · contradiction
  rename_i live
  cases pc with
  | reject => exact (live (.inl rfl)).elim
  | clearStart => exact (before rfl).elim
  | ax =>
    simp only [at_11ea01 text, bind, Option.bind, Option.some.injEq] at h
    subst u
    exact ⟨.result, rfl⟩
  | result =>
    simp only [at_11ea04 text, bind, Option.bind, Option.some.injEq] at h
    subst u
    exact ⟨guard_ite _ .dx .dec, rfl⟩
  | dx =>
    simp only [at_11ea06 text, bind, Option.bind, Option.some.injEq] at h
    subst u
    exact ⟨.badDX, rfl⟩
  | badDX =>
    simp only [at_11ea09 text, bind, Option.bind, Option.some.injEq] at h
    subst u
    exact ⟨guard_ite _ .invalid .reject, rfl⟩
  | invalid =>
    simp only [at_11ea0f text, bind, Option.bind, Option.some.injEq] at h
    subst u
    exact ⟨.joinInvalid, rfl⟩
  | joinInvalid =>
    simp only [at_11ea14 text, bind, Option.bind, Option.some.injEq] at h
    subst u
    exact ⟨.clearStart, rfl⟩
  | dec =>
    simp only [at_11ea5e text, bind, Option.bind, Option.some.injEq] at h
    subst u
    exact ⟨.badAX, rfl⟩
  | badAX =>
    simp only [at_11ea62 text, bind, Option.bind, Option.some.injEq] at h
    subst u
    exact ⟨guard_ite _ .bound .reject, rfl⟩
  | bound =>
    simp only [at_11ea68 text, bind, Option.bind, Option.some.injEq] at h
    subst u
    exact ⟨.large, rfl⟩
  | large =>
    simp only [at_11ea6f text, bind, Option.bind, Option.some.injEq] at h
    subst u
    exact ⟨guard_ite _ .copy .reject, rfl⟩
  | copy =>
    simp only [at_11ea75 text, bind, Option.bind, Option.some.injEq] at h
    subst u
    exact ⟨.ok, rfl⟩
  | ok =>
    simp only [at_11ea78 text, bind, Option.bind, Option.some.injEq] at h
    subst u
    exact ⟨.joinResult, rfl⟩
  | joinResult =>
    simp only [at_11ea7d text, bind, Option.bind, Option.some.injEq] at h
    subst u
    exact ⟨.clearStart, rfl⟩

/-- Prefixes up to and including arrival at the clear loop preserve memory. -/
theorem guard_mem {k : Nat} {x : XSt} {u : S} (h : run k ⟨0x11ea01,x⟩ = some u)
    (text : Text x.m.mem)
    (stop : ∀ j, j < k → ∀ y, run j ⟨0x11ea01,x⟩ = some y → y.pc ≠ 0x11e80a) :
    u.cpu.m.mem = x.m.mem := by
  suffices GuardPC u.pc ∧ u.cpu.m.mem = x.m.mem from this.2
  induction k generalizing u with
  | zero => cases h; exact ⟨.ax, rfl⟩
  | succ k ih =>
    rw [run_add] at h
    cases prev : run k ⟨0x11ea01,x⟩ with
    | none => rw [prev] at h; contradiction
    | some s =>
      rw [prev] at h
      obtain ⟨pc,mem⟩ := ih prev (fun j lt => stop j (Nat.lt_succ_of_lt lt))
      have one : step s = some u := by simpa [run] using h
      obtain ⟨next,eq⟩ := guard_step pc (mem.symm ▸ text) (stop k (Nat.lt_succ_self k) s prev) one
      exact ⟨next, eq.trans mem⟩

#print axioms guard_mem

end FormLang.Architecture.ServiceResidentWitnessElf.Answer
