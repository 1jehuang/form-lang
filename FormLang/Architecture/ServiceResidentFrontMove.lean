import FormLang.Architecture.ServiceResidentFrontDefs
import FormLang.Architecture.ServiceResidentFrontByte

namespace FormLang.Architecture.ServiceResidentWitnessElf.Nonce
open Backend.X64 ServiceResidentPacked ServiceResident.Raw
open ServicePilotWirePoll (Status)

/-- IN advances the cursor but leaves the committed prefix unchanged until MOV. -/
theorem data_step {x : XSt} {d : Status} {s : S} {st : Status} {t : S}
    (h : Text x.m.mem) (p : Tracked x d s) (whereAt : DataSite d s)
    (r : step st d s = some t) : Tracked x d t := by
  have live := p.text h
  cases whereAt with
  | bump pc lt di =>
    rw [taken r pc (at_11e245 live)]
    refine p.same rfl (by omega) (by omega) ?_ rfl rfl (.data (.port ?_ lt ?_))
    · change s.pc + 4 ≠ _; omega
    · change s.pc + 4 = _; omega
    · change (s.di+1)%2^64 = 0x11b408+s.rx+1; omega
  | port pc lt di =>
    rw [taken r pc (at_11e249 live)]
    refine p.same rfl (by omega) (by omega) ?_ rfl rfl (.data (.input ?_ lt di rfl))
    · change s.pc + 5 ≠ _; omega
    · change s.pc + 5 = _; omega
  | input pc lt di dx =>
    rw [taken r pc (at_11e24e live)]
    simp only [act, dx, show (0x3f8 % 65536 == 0x3fd) = false by decide, Bool.false_eq_true, ↓reduceIte]
    have next : s.pc+1 = 0x11e24f := by omega
    refine ⟨lt, ?_, fun _ => p.stack (by omega), .data (.store next (Nat.zero_lt_succ _) di (Hello.low _ _))⟩
    simp [committed, p.memory, pc]
  | store pc pos di byte =>
    rw [taken r pc (at_11e24f live)]
    have next : s.pc+3 = 0x11e252 := by omega
    refine ⟨p.bound, ?_, fun _ => p.stack (by omega), .last (.compare next di)⟩
    have bound := p.bound
    have addr : (s.di+2^64-1)%2^64 = 0x11b408+(s.rx-1) := by omega
    simp only [act, addr, byte, p.memory]
    simp [committed, pc, put_input, Nat.sub_add_cancel pos]

#print axioms data_step
end FormLang.Architecture.ServiceResidentWitnessElf.Nonce
