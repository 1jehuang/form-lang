import FormLang.Architecture.ServiceResidentFrontExterior
import FormLang.Architecture.ServiceResidentBusRegion
import FormLang.Architecture.ServiceResidentTerminal

namespace FormLang.Architecture.ServiceResidentWitnessElf.Nonce.Shared
open BootByteWalk Sys.KBootPages

private theorem read_bound (m : Bytes) (a n : Nat) : readLE m a n < 256^n := by
  induction n generalizing a with
  | zero => simp [readLE]
  | succ n ih =>
    rw [readLE, Nat.pow_succ]
    have := (m a).toNat_lt
    specialize ih (a+1)
    omega

/-- Sequential startup words outside the bus-safe region survive byte projection. -/
theorem initial_word {ram cpu plan x} (boot : Startup.Run ram cpu plan x) (a : Nat)
    (align : a % 8 = 0) (out : ¬ ServiceResidentBus.Safe a) :
    x.m.mem a = BootByteWalk.word (Prime.image x.m.mem) a := by
  refine Eq.trans (Nat.mod_eq_of_lt ?_).symm (Controller.packed x a align).symm
  by_cases inside : ServiceResidentDma.reserved a
  · apply Classical.byContradiction
    intro bad
    apply out
    refine ⟨inside, ?_⟩
    intro t table
    unfold ServicePilotDenied.TableByte at table
    let l := a / 4096 - root t
    let i := a % 4096 / 8
    have slot : a = (root t + l)*4096 + 8*i := by unfold l i; omega
    have high := (boot.armed.source.entries t l (by unfold l; omega) i (by unfold i; omega)).1
    have bound : entry resident (root t + l) i < 256^8 := Controller.fits _ _ _
    rw [slot] at bad
    omega
  · unfold ServiceResidentDma.reserved at inside
    by_cases low : a < 0x100000
    · rw [ServiceResidentWipe.Scrub.startup_low boot a (by omega)]
      exact read_bound _ _ _
    · rw [boot.armed.high a (by omega)]
      exact read_bound _ _ _

end FormLang.Architecture.ServiceResidentWitnessElf.Nonce.Shared
