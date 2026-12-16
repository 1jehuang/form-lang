import FormLang.Architecture.ServiceResidentSubmitCommute
import FormLang.Architecture.ServiceResidentEnrollDrain

namespace FormLang.Architecture.ServiceResidentWitnessElf.Submit
open Backend.X64
open ServicePilotWirePoll (Status)
open Sys.KResident hiding store
open Enroll (S Core machine point)
open ServiceResidentPacked (store write base place)

def frames (ps : List (Nat × Bytes)) : List Sys.KServiceSession.Frame :=
  ps.map fun p => ⟨p.1,p.2⟩

theorem pending {ram x h s} (a : Enroll.Prepared ram x h s) : Intake.Pending s.base [] :=
  a.ready.pending.transport fun _ _ _ => rfl

/-- The next listed row remains free in the fixed 64-bit resident projection. -/
theorem free {x : XSt} {h b i bs ps fs} (ok : Batch.Valid h h.start b)
    (nil : Intake.Pending x []) (split : b.submitted = fs ++ frames ((i,bs)::ps))
    (lt : i < 16) : Scrub.Low.byte (mark (Intake.ingest x fs) b.mask i) (base i) = 0 := by
  rw [checked _ _ _ lt]
  exact (Intake.fresh ok nil split).2 ⟨i,bs⟩ (List.mem_cons_self ..) 0 (by decide)

theorem publish_mark {x : XSt} {m i : Nat} {bs : Bytes} {fs : List Sys.KServiceSession.Frame}
    (lt : i < 16) (sz : bs.length ≤ 268) (onBit : Enroll.testBit m i = true) :
    (place (mark (Intake.ingest x fs) m i) i bs).setM (0x600400+32*i) 1 =
      mark (Intake.ingest x (fs ++ [⟨i,bs⟩])) m (i+1) := by
  rw [placed _ _ _ lt sz, mark_step, ite_eq_left onBit]
  simp only [Intake.ingest, List.foldl_append, List.foldl_cons, List.foldl_nil]

#print axioms pending
#print axioms free
#print axioms publish_mark

end FormLang.Architecture.ServiceResidentWitnessElf.Submit
