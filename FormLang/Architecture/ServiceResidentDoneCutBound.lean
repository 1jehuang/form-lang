import FormLang.Architecture.ServiceResidentDoneObserved

namespace FormLang.Architecture.ServiceResidentWitnessElf.Done
open Backend.X64 Sys.KResident
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)

private theorem moved {st i ops j ok ys} (w : Traffic.Walk st i ops j ok ys) :
    ∃ tail, ops = ys ++ tail := by
  induction w with
  | done => exact ⟨[],rfl⟩
  | stop => exact ⟨_,rfl⟩
  | move _ _ ih =>
    obtain ⟨tail,rfl⟩ := ih
    exact ⟨tail,rfl⟩

private def Within (s t : S) := t.rx ≤ s.rx + 2 ∧
  ∃ xs, t.sent = s.sent ++ xs ∧ List.IsPrefix xs (done 0)

private theorem silent {s t : S} (rx : t.rx ≤ s.rx + 2) (log : t.sent = s.sent) : Within s t :=
  ⟨rx, [], by simp [log], done 0, rfl⟩

private theorem earlier {st d f n s t k u} (p : drive st d f n s = some t)
    (c : Clock st d f s k u) (last : Within s u) : Within s t := by
  obtain ⟨v,run,front,back⟩ := c.cuts n ((c.cost n).mp (by rw [p]; exact nofun))
  have eq := Option.some.inj (run.symm.trans p)
  subst v
  obtain ⟨_,_,_,⟨xs,hx⟩,_⟩ := front.effect
  obtain ⟨_,_,le,⟨ys,hy⟩,_⟩ := back.effect
  obtain ⟨cap,zs,hz,tail,full⟩ := last
  rw [hx,List.append_assoc,hz] at hy
  have e := List.append_cancel_left hy
  exact ⟨Nat.le_trans le cap,xs,hx,ys ++ tail,by rw [← List.append_assoc,← e,full]⟩

/-- Every defined cut in the resident projection, including an unfinished reply. -/
theorem Entry.bounded {ram x h s st d f n t} (a : Entry ram x h s)
    (p : drive st d f n s = some t) :
    t.rx ≤ s.rx + 2 ∧ ∃ xs, t.sent = s.sent ++ xs ∧ List.IsPrefix xs (done 0) := by
  have quiet (cut : ∃ v, Mask.Path st d f n s v ∧ v.rx = s.rx ∧ ¬ Mask.exit v.pc) : Within s t := by
    obtain ⟨v,path,rx,_⟩ := cut
    have eq := Option.some.inj ((Flow.cpu path).run.symm.trans p)
    subst v
    exact silent (by omega) path.effect.2.2.1
  -- Retain the mask-only path on refusal to recover the unchanged TX log.
  rcases a.start.total st d f with inf | ⟨k,u,stuck⟩ | ⟨k,u,c,r,cause,_⟩ |
    ⟨lo,hi,v,_,_,_,_,_,c,sel,_⟩
  · exact quiet (inf.every n)
  · exact quiet (stuck.cuts n (((parked stuck).1 n).mp (by rw [p]; exact nofun)))
  · apply earlier p ((Flow.cpu c.path).clock (.inl r.pc))
    exact silent (by cases cause <;> omega) c.path.effect.2.2.1
  · by_cases stop : Mask.pair d s = 0
    · obtain ⟨j,ok,ops,w,_⟩ := ServiceResident.Abort.finite st v.reads _ (Traffic.send_fixed (done 0))
      obtain ⟨u,r,_⟩ := a.reply c sel stop w
      obtain ⟨tail,e⟩ := moved w
      apply earlier p r.clock
      refine ⟨Nat.le_of_eq r.rx,_,r.sent,tail.map Traffic.Op.byte,?_⟩
      rw [← List.map_append,← e]
      simp [Traffic.send,List.map_map,Function.comp_def,Traffic.Op.byte]
    · have pc : v.pc = 0x11e4c0 := by rw [sel.pc,Mask.acceptPC,ite_eq_right stop]
      exact earlier p ((Flow.cpu c.path).clock (.inr pc))
        (silent (Nat.le_of_eq sel.count) c.path.effect.2.2.1)

#print axioms Entry.bounded

end FormLang.Architecture.ServiceResidentWitnessElf.Done
