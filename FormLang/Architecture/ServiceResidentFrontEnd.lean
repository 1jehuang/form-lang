import FormLang.Architecture.ServiceResidentFrontDefs

namespace FormLang.Architecture.ServiceResidentWitnessElf.Nonce
open Backend.X64
open ServicePilotWirePoll (Status)

theorem end_step {x : XSt} {d : Status} {s : S} {st : Status} {t : S}
    (h : Text x.m.mem) (p : Tracked x d s) (whereAt : EndSite s)
    (r : step st d s = some t) : Tracked x d t := by
  have live := p.text h
  cases whereAt with
  | compare pc di =>
    rw [taken r pc (at_11e252 live)]
    refine p.same rfl (by omega) (by omega) (by simp [act, pc]) rfl rfl
      (.last (.again (by simp [act, pc]) di ?_))
    change (s.di == 0x11b410) = (s.rx == 8)
    rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
    omega
  | again pc di z =>
    rw [taken r pc (at_11e259 live)]
    refine p.same rfl (by omega) (by omega) ?_ rfl rfl ?_
    · cases hz : s.zf <;> simp [act, pc, hz]
    by_cases full : s.rx = 8
    · exact .last (.inspect (by simp [act, pc, z, full]) full)
    · have := p.bound
      exact .poll (.limit (by simp [act, pc, z, full])) (by change s.rx < 8; omega) di
  | inspect pc full =>
    rw [taken r pc (at_11e25b live)]
    exact p.same rfl (by omega) (by omega) (by simp [act, pc]) rfl rfl
      (.last (.reject (by simp [act, pc]) full))
  | reject pc full =>
    rw [taken r pc (at_11e263 live)]
    refine p.same rfl (by omega) (by omega) ?_ rfl rfl ?_
    · cases hz : s.zf <;> simp [act, pc, hz]
    cases hz : s.zf with
    | false => exact .last (.done (by simp [act, pc, hz]) full)
    | true => exact .last (.zero (by simp [act, pc, hz]))
  | zero pc =>
    rw [taken r pc (at_11e203 live)]
    exact p.same rfl (by omega) (by omega) (by simp [act, pc]) rfl rfl
      (.last (.ret (by simp [act, pc]) rfl))
  | ret pc ax =>
    rw [taken r pc (at_11e205 live)]
    have sp := p.stack (by omega)
    have dest : (act st d .ret 1 s).pc = 0x1003da := by
      change s.base.m.mem s.sp = _
      rw [sp, live.slot]
    refine ⟨p.bound, ?_, fun active => False.elim (active dest),
      .last (.failed dest (by simp [act, sp]) ax)⟩
    rw [committed, ite_eq_right (by omega)]
    have mem := p.memory
    rw [committed, ite_eq_right (by omega)] at mem
    exact mem
  | failed pc _ _ | done pc _ => simp [step, stopped, pc] at r

#print axioms end_step
end FormLang.Architecture.ServiceResidentWitnessElf.Nonce
