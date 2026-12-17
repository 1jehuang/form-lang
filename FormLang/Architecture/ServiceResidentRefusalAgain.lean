import FormLang.Architecture.ServiceResidentRefusalReturn

namespace FormLang.Architecture.ServiceResidentWitnessElf.Refusal
open Backend.X64
open ServicePilotLiveDecode (bytes)
open ServicePilotWirePoll (Status)
open ServiceResidentWipe
open Sys.KResident (Entry)
open Packet (Code)

private theorem quiet {st d n s t} (p : Mask.Trail st d n s t) (u w : Status)
    (reads : t.reads = s.reads) (rx : t.rx = s.rx) : Mask.Trail u w n s t := by
  induction n generalizing s with
  | zero => exact p
  | succ n ih =>
    obtain ⟨ok,y,h,rest⟩ := p
    have one : Mask.Trail st d 1 s y := ⟨ok,y,h,rfl⟩
    obtain ⟨a,b,_,replay⟩ := Mask.run_effect one.run
    obtain ⟨c,e,_⟩ := Mask.run_effect (Mask.Trail.run rest)
    have same := replay u w (by intros; omega) (by intros; omega)
    refine ⟨ok,y,?_,ih rest (by omega) (by omega)⟩
    rw [Mask.run] at same
    cases hs : Mask.step u w s <;> rw [hs] at same
    · contradiction
    · exact same

theorem Recovery.again {origin x st d i r out v} (a : Recovery origin x st d i r out v) (u w : Status) :
    Recovery origin x u w i r out v :=
  { a with body := quiet a.body u w a.reads a.rx }

#print axioms Recovery.again

end FormLang.Architecture.ServiceResidentWitnessElf.Refusal
