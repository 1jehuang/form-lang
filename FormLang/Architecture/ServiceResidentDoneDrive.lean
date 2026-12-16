import FormLang.Architecture.ServiceResidentDoneShape
import FormLang.Architecture.ServiceResidentMaskPath

namespace FormLang.Architecture.ServiceResidentWitnessElf.Done
open Backend.X64 Sys.KResident
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)

/-- One instruction dispatch, with the existing idle excursion at its CALL
target. The mask, DONE transmit loops and saved epilogue all operate on
the same registers and memory. No extra step or state change at a join. -/
def tick (st d : Status) (f : Mask.Supply) (s : S) : Option S :=
  if Site s.pc then step st s else Mask.advance st d f s

def drive (st d : Status) (f : Mask.Supply) : Nat → S → Option S
  | 0, s => some s
  | n+1, s => do drive st d f n (← tick st d f s)

/-- Evidence that all decoded accesses in a mixed path are covered. -/
inductive Flow (st d : Status) (f : Mask.Supply) : Nat → S → S → Prop where
  | cpu {n s t} : Mask.Path st d f n s t → Flow st d f n s t
  | tx {n s t} : Trail st n s t → Flow st d f n s t
  | join {n s u k t} : Flow st d f n s u → Flow st d f k u t → Flow st d f (n+k) s t

variable {st d : Status} {f : Mask.Supply} {n : Nat} {s t : S}

theorem drive_add (st d : Status) (f : Mask.Supply) (n k : Nat) (s : S) :
    drive st d f (n+k) s = (drive st d f n s).bind (drive st d f k) := by
  induction n generalizing s with
  | zero => rw [Nat.zero_add, drive]; rfl
  | succ n ih =>
    rw [Nat.succ_add, drive, drive]
    cases tick st d f s with
    | none => rfl
    | some t => exact ih t

private theorem cpu (h : Mask.Trail st d n s t) : drive st d f n s = some t := by
  induction n generalizing s with
  | zero => rw [drive, show s = t from h]
  | succ n ih =>
    obtain ⟨a,u,e,r⟩ := h
    have lo := a.lo
    have hi := a.hi
    have off : ¬ Site s.pc := by unfold Site; omega
    rw [drive,tick,ite_eq_right off,Mask.advance,ite_eq_right (by omega),e]
    exact ih r

theorem prior (h : Mask.Path st d f n s t) : drive st d f n s = some t := by
  induction h with
  | cpu h => exact cpu h
  | @irq s _ pc _ _ _ _ _ wake =>
    have off : ¬ Site s.pc := by rw [pc]; decide
    rw [drive,tick,ite_eq_right off,Mask.advance,ite_eq_left pc,wake]; rfl
  | join _ _ l r => rw [drive_add,l]; exact r

theorem transmit (h : Trail st n s t) : drive st d f n s = some t := by
  induction n generalizing s with
  | zero => rw [drive, show s = t from h]
  | succ n ih =>
    obtain ⟨a,u,e,r⟩ := h
    rw [drive,tick,ite_eq_left a.code,e]
    exact ih r

theorem Flow.run (h : Flow st d f n s t) : drive st d f n s = some t := by
  induction h with
  | cpu h => exact prior h
  | tx h => exact transmit h
  | join _ _ l r => rw [drive_add,l]; exact r

#print axioms drive_add
#print axioms prior
#print axioms transmit
#print axioms Flow.run

end FormLang.Architecture.ServiceResidentWitnessElf.Done
