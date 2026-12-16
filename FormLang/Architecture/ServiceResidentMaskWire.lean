import FormLang.Architecture.ServiceResidentMaskPlan
import FormLang.Architecture.ServiceResidentFabric

namespace FormLang.Architecture.ServiceResidentWitnessElf.Mask
open Backend.X64 Sys.KResident
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)
open ServiceResident.Grant

variable {st d : Status} {s : S} {x : XSt} {f : Supply}

/-- Both bytes after READY lie inside the session, independently of the tail. -/
theorem wire {input output h bs es u} (a : Session input output h bs es u)
    (tail : Status) (rx : s.rx = h.bytes.length) :
    pair (offered input tail) s = requested bs ∧ requested bs &&& h.enabled = requested bs ∧
    (requested bs = 0 ↔ bs = []) := by
  cases a with
  | run _ trace =>
    cases trace with
    | stop => simp [pair, rx, offered, word, requested]
    | turn ok _ =>
      refine ⟨?_, ok.subset, by simp [requested, ok.nonempty]⟩
      have fit := ok.maskFits
      simp [pair, rx, offered, Batch.bytes, putLE, word, requested]
      omega

#print axioms wire
end FormLang.Architecture.ServiceResidentWitnessElf.Mask
