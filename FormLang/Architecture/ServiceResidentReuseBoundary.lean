import FormLang.Architecture.ServiceResidentReuseReplay
import FormLang.Architecture.ServiceResidentReuseBreak
import FormLang.Architecture.ServiceResidentReuseLedger
import FormLang.Architecture.ServiceResidentReuseOutside

namespace FormLang.Architecture.ServiceResident.Grant.Restart.Reuse
open Backend.X64 (XSt)
open ServiceResidentWitnessElf
open Sys.KResident Sys.KResident.Review
open Sys.KResident.Rate (Snapshot Record)
open ServiceResidentBus (Pulse ticks events)
open Hardware.ServiceDma (Reply)
open ServiceResidentDma (Event)
open ServicePilotLiveDecode (bytes)

/-- The record cut and the two byte-machine runs share the *same*
intermediate snapshot, including the rate bucket. No plan index is spent
by a gap. The two logs are cuts of the actual outputs, not fresh runs. -/
theorem Path.boundary {p env i a ram ps qs z m rs es xs}
    (r : Path p env i a ram (ps ++ qs) z m rs es) (rec : Recorded p a (ps ++ qs) z xs) :
    ∃ b mid ys zs us vs fs gs,
      xs = ys ++ zs ∧ rs = us ++ vs ∧ es = fs ++ gs ∧
      Recorded p a ps b ys ∧ Recorded p b qs z zs ∧
      Path p env i a ram ps b mid us fs ∧ Path p env (i + count ps) b mid qs z m vs gs ∧
      ledger ps = some fs ∧ ledger qs = some gs ∧
      Outer.Trace ram (history env i ps) mid us ∧ (0 < count ps → ServiceResidentWipe.Cleared mid) := by
  obtain ⟨b,mid,us,vs,fs,gs,left,right,out,entries⟩ := r.split
  obtain ⟨c,ys,zs,records,first,second⟩ := rec.cut
  have eq : b = c := Option.some.inj (left.replay_eq.symm.trans first.replays.1)
  subst c
  exact ⟨b,mid,ys,zs,us,vs,fs,gs,records,out,entries,first,second,left,right,
    left.ledger_eq,right.ledger_eq,left.devices,left.clearing.2⟩

#print axioms Path.boundary

end FormLang.Architecture.ServiceResident.Grant.Restart.Reuse
