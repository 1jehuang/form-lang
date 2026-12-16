import FormLang.Architecture.ServiceResidentSharedRun

namespace FormLang.Architecture.ServiceResidentWitnessElf.Nonce.Shared
open Backend.X64 (XSt)
open ServicePilotWirePoll (Status)
open ServiceResidentWipe

theorem join (x : XSt) (ie : Bool) (st d : Status) (q r : List ServiceResidentBus.Pulse)
    (v : State) : Shared.run x ie st d (q ++ r) v = (do
      let (u,l) ← Shared.run x ie st d q v
      let (w,k) ← Shared.run x ie st d r u
      pure (w,l ++ k)) := by
  induction q generalizing v with
  | nil =>
    simp only [List.nil_append, Shared.run, bind, Option.bind]
    cases Shared.run x ie st d r v <;> rfl
  | cons p q ih =>
    cases p with
    | cpu =>
      simp only [List.cons_append, Shared.run, ih]
      cases stepAt x ie st d v <;> rfl
    | io e =>
      simp only [List.cons_append, Shared.run, ih]
      cases Shared.run x ie st d q (install (ServiceResidentDma.run resident [e] v.memory).1 v) with
      | none => rfl
      | some a =>
        obtain ⟨u,l⟩ := a
        simp only [bind, Option.bind, pure]
        cases Shared.run x ie st d r u <;> simp [List.append_assoc]

theorem failed {x ie st d q} (h : execute x ie st d q = none)
    (r : List ServiceResidentBus.Pulse) : execute x ie st d (q ++ r) = none := by
  unfold execute at h ⊢
  rw [Shared.join, h]
  rfl

#print axioms Shared.join
#print axioms Shared.failed
end FormLang.Architecture.ServiceResidentWitnessElf.Nonce.Shared
