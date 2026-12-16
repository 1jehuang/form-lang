import FormLang.Architecture.ServiceResidentOuterDefs

namespace FormLang.Architecture.ServiceResidentWitnessElf.Outer
open Backend.X64 (XSt)
open ServiceResidentDma (reserved)
open ServicePilotLiveDecode (bytes)
open BootByteWalk (Bytes)
open Hardware.ServiceDma
open ServiceResidentDma (Event requests)

/-- Exterior memory and ordered device replies for the resident projection. -/
def Trace (ram : Bytes) (q : List Event) (m : Bytes) (rs : List Reply) : Prop :=
  AgreeOutside reserved m (Hardware.ServiceDma.run (requests q) ram).1 ∧
  rs = (Hardware.ServiceDma.run (requests q) ram).2

private theorem run_events_append (q t : List Event) (ram : Bytes) :
    run (requests (q ++ t)) ram =
      ((run (requests t) (run (requests q) ram).1).1,
       (run (requests q) ram).2 ++ (run (requests t) (run (requests q) ram).1).2) := by
  induction q generalizing ram with
  | nil => rfl
  | cons e q ih => cases e <;> simp only [List.cons_append, requests, run, ih]

theorem Trace.join {ram q m rs t n us} (a : Trace ram q m rs) (b : Trace m t n us) :
    Trace ram (q ++ t) n (rs ++ us) := by
  obtain ⟨mem, replies⟩ := run_agree (requests t) a.1
  unfold Trace
  rw [run_events_append, a.2, b.2, replies]
  exact ⟨fun i hi => (b.1 i hi).trans (mem i hi), rfl⟩

theorem Trace.move {ram q m rs n} (a : Trace ram q m rs) (eq : AgreeOutside reserved n m) :
    Trace ram q n rs :=
  ⟨fun i hi => (eq i hi).trans (a.1 i hi), a.2⟩

#print axioms Trace.join
#print axioms Trace.move

end FormLang.Architecture.ServiceResidentWitnessElf.Outer
