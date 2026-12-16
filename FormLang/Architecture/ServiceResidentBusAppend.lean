import FormLang.Architecture.ServiceResidentBusRun

/-! Schedule decomposition for the sequential resident projection only. -/
namespace FormLang.Architecture.ServiceResidentBus
open ServiceResidentWipe.Scrub (S)

theorem ticks_append (q r : List Pulse) : ticks (q ++ r) = ticks q + ticks r := by
  induction q with
  | nil => simp [ticks]
  | cons p q ih => cases p <;> simp [ticks, ih, Nat.succ_add]

theorem events_append (q r : List Pulse) : events (q ++ r) = events q ++ events r := by
  induction q with
  | nil => simp [events]
  | cons p q ih => cases p <;> simp [events, ih]

theorem split (q : List Pulse) (k : Nat) (lt : k < ticks q) :
    ∃ a b, q = a ++ .cpu :: b ∧ ticks a = k := by
  induction q generalizing k with
  | nil => simp [ticks] at lt
  | cons p q ih =>
    cases p with
    | io e =>
      obtain ⟨a,b,h,t⟩ := ih k lt
      exact ⟨.io e :: a, b, congrArg (List.cons (.io e)) h, t⟩
    | cpu =>
      cases k with
      | zero => exact ⟨[], q, rfl, rfl⟩
      | succ k =>
        obtain ⟨a,b,h,t⟩ := ih k (Nat.lt_of_succ_lt_succ lt)
        exact ⟨.cpu :: a, b, congrArg (List.cons .cpu) h, congrArg Nat.succ t⟩

theorem join (b : ByteArray) (f : Sense) (q r : List Pulse) (s : S) (m : BootByteWalk.Bytes) :
    ServiceResidentBus.run b f (q ++ r) s m = (do
      let (u,n,l) ← ServiceResidentBus.run b f q s m
      let (v,o,w) ← ServiceResidentBus.run b f r u n
      pure (v,o,l ++ w)) := by
  induction q generalizing s m with
  | nil =>
    simp only [List.nil_append, run, bind, Option.bind]
    cases run b f r s m <;> rfl
  | cons p q ih =>
    cases p with
    | cpu =>
      simp only [List.cons_append, run, ih]
      cases fire f s m <;> rfl
    | io e =>
      simp only [List.cons_append, run, ih]
      cases run b f q s (ServiceResidentDma.run b [e] m).1 with
      | none => rfl
      | some a =>
        obtain ⟨u,n,l⟩ := a
        simp only [bind, Option.bind, pure]
        cases run b f r u n <;> simp [List.append_assoc]

#print axioms ticks_append
#print axioms events_append
#print axioms split
#print axioms join
end FormLang.Architecture.ServiceResidentBus
