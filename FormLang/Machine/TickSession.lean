import FormLang.Machine.TickSite
import FormLang.Machine.FixedTick

/-! The machine transition for every session boundary, not just steps
in the original start function. -/
namespace FormLang.Machine.TickSession
open Proc GateOrigins Supervisor Session Spine CutPulse

variable {i : Inputs} {f : File} {k : Kernel.Image} {sz : Sizes} {before : BootPages.RAM}
  {s : State Out} {t v t' : AtCPU} {env : Nat → Input} {j : Nat}

private theorem fixed {x : Out} {p : Native} {r : Route}
    (h : Kernel.Admitted i f k) (z : s.out.next = .inside x) (init : t.out.next = .inside p)
    (agree : Match f k sz s.top x p) (loc : At k sz s.top x r) (special : ∀ d, r ≠ .site d)
    (done : perform f k (env j) t = some t') :
    BareCPU.run f env j (SourceClock.width k s) t = some t' := by
  have hit := select h loc
  have len : SourceClock.width k s = 1 := by
    simp only [SourceClock.width,z,hit]
    cases r <;> try rfl
    exact (special _ rfl).elim
  have pos := agree.agree.1.trans loc.pc
  have fetch := FixedTick.special (p := p) h loc.valid special pos agree.intact
    t.saved (env j).sample t.out.bank
  simp only [perform,init,target,agree.agree.1,hit] at done
  simp only [len,BareCPU.run,BareCPU.step,init,fetch,Option.map_some,Option.bind_some]
  exact done

theorem same (h : Kernel.Admitted i f k) (sizes : Sized k sz)
    (link : Link f k sz before s t) (ok : Session.Allowed f k s (env j))
    (done : perform f k (env j) t = some t') :
    ∃ v', BareCPU.run f env j (SourceClock.width k s) t = some v' ∧ Sync f k t' v' := by
  have rel := link.pair.next
  cases z : s.out.next <;> cases init : t.out.next <;> rw [z,init] at rel
  all_goals cases rel
  · rename_i x p agree
    obtain ⟨r,loc⟩ := agree.here
    by_cases spec : ∃ d, r = .site d
    · obtain ⟨d,rfl⟩ := spec
      have hit := select h loc
      simp only [Session.Allowed,z,Supervisor.Defined,hit] at ok
      simp only [perform,init,target,agree.agree.1,hit,Option.some.injEq] at done
      subst t'
      have len : SourceClock.width k s = d.cost := by simp [SourceClock.width,z,hit]
      rw [len]
      exact TickSite.site h sizes link.ceiling agree loc ok.1 init env j
    · exact ⟨_,fixed h z init agree loc (fun d e => spec ⟨d,e⟩) done, .same _⟩
  · rename_i a m _ intact
    have disj : ∀ u, a = .user u → ∀ r, (env j).user u m t.out.bank = some r → Apart f r.writes := by
      intro u eq
      subst a
      rw [← link.pair.state]
      simpa only [Session.Allowed,z] using ok
    refine ⟨t',?_,.same _⟩
    simp only [SourceClock.width,z,BareCPU.run,FixedTick.outside h init intact disj,done,Option.bind_some]

theorem advance (h : Kernel.Admitted i f k) (sizes : Sized k sz)
    (link : Link f k sz before s t) (ok : Session.Allowed f k s (env j))
    (sync : Sync f k t v) (done : perform f k (env j) t = some t') :
    ∃ v', BareCPU.run f env j (SourceClock.width k s) v = some v' ∧ Sync f k t' v' := by
  cases sync with
  | same => exact same h sizes link ok done
  | @de r d ip q m mem lo hi code =>
    have rel := link.pair.next
    have len : SourceClock.width k s = 1 := by
      unfold SourceClock.width
      cases c : s.out.next <;> rw [c] at rel <;> cases rel
    have quiet : some (faulted r m d.pc) = some t' := done
    cases quiet
    rw [len]
    exact ⟨_,rfl,.de mem lo hi code⟩

end FormLang.Machine.TickSession
