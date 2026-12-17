import FormLang.Architecture.ServiceResidentConformInput

namespace FormLang.Architecture.ServiceResidentWitnessElf.Conform
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S machine)
open Sys.KResident (Header Batch Entry)
open Circulate (Row End invoice)
open Roundtrip (Port Turn Session Safe Final Leg Result)
open ServiceResidentBus (Pulse ticks)
open Bootstrap (Source log Endpoint Released)
open ServiceResidentWipe
open Sys.KResident (Dialogue play readBatch readBatch_iff readHeader readHeader_iff bank)
open Sys.KServiceSession (Frame)
open Sys.KService (Bank)

def lastRx : End → Nat
  | .next _ _ io => io.rx
  | .full _ _ t => t.rx
  | .refused (.post (.scrub t _)) => t.rx
  | .refused _ => 0

theorem chain_rx {ram origin h f st d n s es first x io rows out}
    (p : Circulate.Chain ram origin h f st d n s es first x io rows out) : io.rx ≤ lastRx out := by
  induction p with
  | done => exact Nat.le_refl _
  | full _ _ _ _ recov => exact Nat.le_of_eq recov.rx.symm
  | refused a erased =>
    have ex := a.exchange
    dsimp only at ex
    cases ex with
    | short _ recov => exact Nat.le_of_eq recov.rx.symm
    | refused _ echo recov => exact Nat.le_trans echo.path.causal.2.1 (Nat.le_of_eq recov.rx.symm)
    | accepted => obtain ⟨_, _, eq, _⟩ := erased; cases eq
  | more a _ ih =>
    have ex := a.exchange
    dsimp only at ex
    cases ex with
    | accepted _ echo => exact Nat.le_trans echo.path.causal.2.1 ih

theorem arrives {ram x h p rows out dst} (a : Roundtrip.Arrive ram x h p rows out dst) :
    lastRx out = rx dst := by cases a <;> rfl

#print axioms chain_rx
#print axioms arrives

end FormLang.Architecture.ServiceResidentWitnessElf.Conform
