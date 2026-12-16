import FormLang.Architecture.ServiceResidentFrontDefs

namespace FormLang.Architecture.ServiceResidentWitnessElf.Nonce
open Backend.X64
open ServicePilotWirePoll (Status)

theorem poll_step {x : XSt} {d : Status} {s : S} {st : Status} {t : S}
    (h : Text x.m.mem) (p : Tracked x d s) (whereAt : PollSite s)
    (space : s.rx < 8) (addr : s.di = 0x11b408+s.rx)
    (r : step st d s = some t) : Tracked x d t := by
  have code := p.text h
  cases whereAt
  case' error pc => rw [taken r pc (at_11e243 code)]
  case' clean pc => rw [taken r pc (at_11e241 code)]
  case' test pc => rw [taken r pc (at_11e23f code)]
  case' input pc dx =>
    rw [taken r pc (at_11e23e code)]
    simp only [act, dx, show (1021 % 65536 == (1021 : Nat)) = true by decide, ↓reduceIte]
  case' port pc => rw [taken r pc (at_11e239 code)]
  case' empty pc => rw [taken r pc (at_11e237 code)]
  case' dec pc => rw [taken r pc (at_11e234 code)]
  case' hit pc => rw [taken r pc (at_11e232 code)]
  case' ready pc => rw [taken r pc (at_11e230 code)]
  case' jump pc => rw [taken r pc (at_11e227 code)]
  case' limit pc => rw [taken r pc (at_11e222 code)]
  all_goals
    simp only [act, pc]
    try split
    all_goals
      refine p.same rfl (by rw [pc]; decide) (by rw [pc]; decide)
        (by simp) rfl rfl ?_
  · exact .poll (.jump rfl) space addr
  · exact .poll (.port rfl) space addr
  · exact .poll (.hit rfl) space addr
  · exact .poll (.dec rfl) space addr
  · exact .data (.bump rfl space addr)
  · exact .poll (.empty rfl) space addr
  · exact .last (.zero rfl)
  · exact .poll (.port rfl) space addr
  · exact .poll (.input rfl rfl) space addr
  · exact .poll (.test rfl) space addr
  · exact .poll (.clean rfl) space addr
  · exact .poll (.ready rfl) space addr
  · exact .poll (.error rfl) space addr
  · exact .last (.zero rfl)

#print axioms poll_step
end FormLang.Architecture.ServiceResidentWitnessElf.Nonce
