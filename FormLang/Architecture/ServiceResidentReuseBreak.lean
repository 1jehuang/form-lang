import FormLang.Architecture.ServiceResidentReusePath
import FormLang.Architecture.ServiceResidentReuseAppend

namespace FormLang.Architecture.ServiceResident.Grant.Restart.Reuse
open Backend.X64 (XSt)
open ServiceResidentWitnessElf
open Sys.KResident Sys.KResident.Review
open Sys.KResident.Rate (Snapshot Record)
open ServiceResidentBus (Pulse ticks events)
open Hardware.ServiceDma (Reply)
open ServiceResidentDma (Event)
open ServicePilotLiveDecode (bytes)

/-- Cut a resident path at a part boundary, retaining the actual intermediate RAM. -/
theorem Path.split {p env i a ram ps qs z m rs es}
    (r : Path p env i a ram (ps ++ qs) z m rs es) :
    ∃ b mid us vs fs gs, Path p env i a ram ps b mid us fs ∧
      Path p env (i + count ps) b mid qs z m vs gs ∧ rs = us ++ vs ∧ es = fs ++ gs := by
  induction ps generalizing i a ram rs es with
  | nil => exact ⟨a, ram, [], rs, [], es, .nil .., r, rfl, rfl⟩
  | cons part ps ih =>
    cases part <;> rw [List.cons_append] at r
    case boot =>
      cases r with
      | boot first later =>
        obtain ⟨b, mid, us, vs, fs, gs, left, right, rfl, rfl⟩ := ih later
        rw [count, Nat.add_comm (count ps) 1, ← Nat.add_assoc]
        exact ⟨b, mid, _, vs, _, gs, .boot first left, right,
          (List.append_assoc ..).symm, (List.append_assoc ..).symm⟩
    case gap =>
      cases r with
      | gap ok later =>
        obtain ⟨b, mid, us, vs, fs, gs, left, right, hrs, hes⟩ := ih later
        exact ⟨b, mid, us, vs, fs, gs, .gap ok left, right, hrs, hes⟩

theorem Path.join {p env i a ram ps b mid us fs qs z m vs gs}
    (r : Path p env i a ram ps b mid us fs)
    (s : Path p env (i + count ps) b mid qs z m vs gs) :
    Path p env i a ram (ps ++ qs) z m (us ++ vs) (fs ++ gs) := by
  induction r with
  | nil => exact s
  | gap ok _ ih => exact .gap ok (ih s)
  | boot first _ ih =>
    rw [count, Nat.add_comm _ 1, ← Nat.add_assoc] at s
    rw [List.append_assoc, List.append_assoc]
    exact .boot first (ih s)

#print axioms Path.split
#print axioms Path.join

end FormLang.Architecture.ServiceResident.Grant.Restart.Reuse
