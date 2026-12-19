import FormLang.Machine.EndToEnd

namespace FormLang.Machine.TraceObservation
open Proc Spine Supervisor Session EndToEnd GateOrigins
variable {i : Inputs} {f : File} {k : Kernel.Image} {w : World} {n : Nat}
    {t : State Native} {m : RAM} {e : Supervisor.End}

private theorem previous {s : State Out} {a : Session.Input}
    (h : (advance k a s).out.next = .outside e m) :
    s.out.next = .outside e m ∨ ∃ x, s.out.next = .inside x ∧
      (source k a.sample s.out.bank x).next = .outside e m := by
  unfold advance at h
  cases q : s.out.next with
  | inside x => rw [q] at h; exact .inr ⟨x,rfl,h⟩
  | outside z b =>
    left
    rw [q] at h
    cases z <;> simp only [quiet,q] at h
    · split at h
      · contradiction
      · exact h
    all_goals exact h

private theorem earlier (h : (spec f k w n).out.next = .outside e m) :
    ∃ j < n, ∃ x, (spec f k w j).out.next = .inside x ∧
      (source k (w.input j).sample (spec f k w j).out.bank x).next = .outside e m := by
  induction n with
  | zero => contradiction
  | succ n ih =>
    rw [spec] at h
    rcases previous h with old | fresh
    · obtain ⟨j,hj,hx⟩ := ih old
      exact ⟨j,Nat.lt_succ_of_lt hj,hx⟩
    exact ⟨n,Nat.lt_succ_self _,fresh⟩

theorem origin (file : Kernel.admit i f = .ok k) (ok : EndToEnd.Defined f k w n)
    (run : machine f k w n = some t) (exit : t.out.next = .outside e m) :
    Supervisor.Normal e ∧ ∃ j < n, ∃ x r sz, (spec f k w j).out.next = .inside x ∧
      At k sz (spec f k w j).top x r ∧ locate k x.pc = some r ∧
      (sourceAt k (w.input j).sample (spec f k w j).out.bank x r).next = .outside e m := by
  have h := Kernel.admitted file
  obtain ⟨sz,z⟩ := SlotFit.valid h.slots
  obtain ⟨v,hv,l⟩ := linked h z ok
  rw [run] at hv
  cases hv
  have pair := l.pair.next
  rw [exit] at pair
  cases q : (spec f k w n).out.next <;> rw [q] at pair <;> cases pair
  refine ⟨by assumption, ?_⟩
  obtain ⟨j,hj,x,hx,step⟩ := earlier q
  obtain ⟨u,_,lj⟩ := linked h z (w := w) (n := j) (fun a ha => ok a (Nat.lt_trans ha hj))
  have p := lj.pair.next
  rw [hx] at p
  cases b : u.out.next <;> rw [b] at p <;> cases p
  rename_i rel
  obtain ⟨r,hr⟩ := rel.here
  have loc := select h hr
  refine ⟨j,hj,x,r,sz,hx,hr,loc,?_⟩
  simpa only [source,loc] using step

def Validated (x : Out) (a : Word) (u : TrapReturn.User) (m : RAM) :=
  let v := PackedTrap.view x.frame.mem a
  v 136 < 0x800000000000 ∧ v 160 < 0x800000000000 ∧
    u = TrapReturn.expected v ∧ m = ReturnBytes.write x.frame.mem a

private theorem released {x : Out} {a : Word} {b : Ports.Bank} {u : TrapReturn.User}
    (h : (release b x.frame.mem a).next = .outside (.user u) m) : Validated x a u m := by
  simp only [release] at h
  split at h
  · rename_i good
    cases h
    exact ⟨good.1,good.2,rfl,rfl⟩
  cases h

theorem user {u : TrapReturn.User} (file : Kernel.admit i f = .ok k)
    (ok : EndToEnd.Defined f k w n) (run : machine f k w n = some t)
    (exit : t.out.next = .outside (.user u) m) :
    UserSafe u ∧ ∃ j < n, ∃ x, (spec f k w j).out.next = .inside x ∧
      ((locate k x.pc = some .trapReturn ∧ PackedTrap.view x.frame.mem x.frame.sp 144 = 35 ∧
        Validated x x.frame.sp u m) ∨
       (locate k x.pc = some (.port .enter) ∧ Primitives.Op.enter.present k.raw ∧
        Separate f (Observable.regs x .di) ∧ Validated x (Observable.regs x .di) u m)) := by
  obtain ⟨safe,j,hj,x,r,sz,hx,hr,loc,step⟩ := origin file ok run exit
  refine ⟨safe,j,hj,x,hx,?_⟩
  cases r <;> simp only [sourceAt] at step
  case startReturn => cases step
  case trapReturn =>
    split at step
    · exact .inl ⟨loc,by assumption,released step⟩
    cases step
  case site d => split at step <;> cases step
  case port o =>
    unfold port at step
    split at step
    · cases step
    · cases step
    · rename_i a ac
      obtain ⟨rfl,rfl⟩ := ReturnIface.enter_spec ac
      have allowed := ok j hj
      simp only [Session.Allowed,hx,Supervisor.Defined,loc] at allowed
      exact .inr ⟨loc,hr.valid,allowed.1.2.2 rfl,released step⟩
    · unfold idling at step
      split at step <;> cases step

theorem divide {pc : Nat} (file : Kernel.admit i f = .ok k)
    (ok : EndToEnd.Defined f k w n) (run : machine f k w n = some t)
    (exit : t.out.next = .outside (.divide pc) m) :
    ∃ j < n, ∃ x d, (spec f k w j).out.next = .inside x ∧ x.pc = pc ∧
      x.frame.mem = m ∧ d ∈ k.sites ∧ d.pc = pc ∧ locate k pc = some (.site d) ∧
      OnlyFault.DE d.stmt x.frame := by
  obtain ⟨_,j,hj,x,r,sz,hx,hr,loc,step⟩ := origin file ok run exit
  cases r <;> simp only [sourceAt] at step
  case startReturn => cases step
  case site d =>
    split at step
    · rename_i bad
      cases step
      exact ⟨j,hj,x,d,hx,rfl,rfl,hr.valid,hr.pc.symm,loc,(OnlyFault.eval_none_iff ..).mp bad⟩
    cases step
  case trapReturn =>
    split at step
    · simp only [release] at step
      split at step <;> cases step
    cases step
  case port o =>
    unfold port at step
    split at step
    · cases step
    · cases step
    · simp only [release] at step
      split at step <;> cases step
    · unfold idling at step
      split at step <;> cases step

theorem no_missing (file : Kernel.admit i f = .ok k) (ok : EndToEnd.Defined f k w n)
    (run : machine f k w n = some t) (pc : Nat) : t.out.next ≠ .outside (.missing pc) m :=
  fun exit => (origin file ok run exit).1

/-- Every adjacent pair is realized by the actual partial target interpreter. -/
theorem realized (file : Kernel.admit i f = .ok k) (ok : EndToEnd.Defined f k w n)
    (j : Nat) (hj : j < n) :
    ∃ a b, machine f k w j = some a ∧ machine f k w (j+1) = some b ∧
      perform f k (w.input j) a = some b ∧ readCPU a = readSpec (spec f k w j) ∧
      readCPU b = readSpec (spec f k w (j+1)) := by
  have h := Kernel.admitted file
  obtain ⟨sz,z⟩ := SlotFit.valid h.slots
  obtain ⟨a,ha,la⟩ := linked h z (w := w) (n := j) (fun d hd => ok d (Nat.lt_trans hd hj))
  obtain ⟨b,hb,lb⟩ := linked h z (w := w) (n := j+1) (fun d hd => ok d (Nat.lt_of_lt_of_le hd hj))
  refine ⟨a,b,ha,hb,?_,(observed la).1,(observed lb).1⟩
  simpa only [machine,ha,Option.bind_some] using hb

end FormLang.Machine.TraceObservation
