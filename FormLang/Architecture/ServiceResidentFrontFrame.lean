import FormLang.Architecture.ServiceResidentFrontReached
import FormLang.Architecture.ServiceResidentFrontTape
import FormLang.Architecture.ServiceResidentFrontErase
import FormLang.Architecture.ServiceResidentFrontExterior

namespace FormLang.Architecture.ServiceResidentWitnessElf.Nonce
open Backend.X64 ServiceResidentWipe ServiceResident.Raw
open ServicePilotWirePoll (Status)
open ServicePilotLiveDecode (bytes)

variable {ram cpu plan} {x : XSt} {ie : Bool} {st d : Status} {v : State}

/-- What the actual CALL-to-input run exposes at a cut. The byte equation
uses the accumulated live setup image, not the intended contents of the ring. -/
structure Frame (ram : BootByteWalk.Bytes) (x : XSt) (ie : Bool) (st d : Status) (v : State) : Prop
    where
  path : Reached x ie st d v
  kept : Prime.Keeps x.m.mem v.seed
  fixed : ∀ a, ¬Written a → v.memory a = Prime.image x.m.mem a
  outer : Hardware.ServiceDma.AgreeOutside ServiceResidentDma.reserved v.memory ram
  ready : ServiceResidentPages.Ready resident v.memory

private theorem set_frame {p} (set : Prime.Setup x p) : Prime.Keeps x.m.mem p.mem := by
  obtain ⟨u,c⟩ := set.cuts 1419 (Nat.le_refl _)
  obtain rfl := Option.some.inj (c.taken.symm.trans set.actual)
  exact c.frame

theorem Reached.keeps (r : Reached x ie st d v) (boot : Startup.Run ram cpu plan x) :
    Prime.Keeps x.m.mem v.seed := by
  cases r with
  | setup q => exact (setup_at boot q).2.1
  | serial set _ | scrub set _ | intake set _ | refusal set _ _ _ => exact set_frame set

/-- At most the CALL slot, GP page, nonce bytes, and the executed prefix of
zero stores can change. This includes rejected greetings. -/
theorem Reached.at_byte (r : Reached x ie st d v) (a : Nat) :
    v.memory a = if Covers ((writes resident).take v.erased.length) a then 0 else
      if 0x11b408 ≤ a ∧ a < 0x11b408+v.written then d (a-0x11b408) else Prime.image v.seed a := by
  rw [r.erasure.2.2,partialWipe,erase_exact,r.source_eq]

theorem Reached.fixed (r : Reached x ie st d v) (keep : Prime.Keeps x.m.mem v.seed)
    (a : Nat) (away : ¬Written a) : v.memory a = Prime.image x.m.mem a := by
  have le : v.written ≤ 8 := by
    obtain ⟨le,⟨eq,_⟩ | ⟨eq,_⟩⟩ := r.pending <;> omega
  have out : ¬(0x11b408 ≤ a ∧ a < 0x11b408 + v.written) := by
    unfold Written Scanned at away
    omega
  rw [r.erasure.2.2, (prefix_bounds Return.wipeCode _ _).2 a away,
    r.source_eq, ite_eq_right out, intact keep a away]

theorem frame {n} (boot : Startup.Run ram cpu plan x) (path : launch x ie st d n = some v) :
    Frame ram x ie st d v := by
  have r := reached boot path
  have keep := r.keeps boot
  have fixed := r.fixed keep
  obtain ⟨out,ready⟩ := original_frame boot fixed
  exact ⟨r,keep,fixed,out,ready⟩

#print axioms Reached.at_byte
#print axioms Reached.fixed
#print axioms frame
end FormLang.Architecture.ServiceResidentWitnessElf.Nonce
