import FormLang.Stage2.LogicGuestDispatch

/-! Whole checker execution starting from the packed input. Only the input
slice is initialized by the caller. All registers, sentinel slots, context,
stack, scope, parent links and verdict may initially contain arbitrary data. -/
namespace FormLang.Stage2.LogicGuest
open Isa SelfHost SelfHost.Stage1 AffineGuest LogicCheck

private def initialized (m : Mem) (root : Nat) : Mem :=
  upd (upd (upd (upd (upd (upd m 6000 root) 24000 root) 6001 0) 6002 root) 6003 0) 56002 0

private theorem initialized_ram {m : Mem} (d : Layout) (input : At m base d.frame)
    {n : Nat} (bound : n ≤ 8192) :
    Ram d (initialized m d.root) n 0 [⟨d.root,[],[]⟩] := by
  have frame : At (initialized m d.root) base d.frame := by
    unfold initialized
    repeat' first | exact input | apply At_upd_out _ (Or.inl (by decide))
  refine ⟨⟨frame,by simp [initialized],by simp [initialized],by simp [initialized]⟩,
    by simp; omega, by omega, ?_⟩
  refine ⟨⟨⟨?_,d.valid,?_,⟨At_nil _ _,by simp⟩⟩,?_,trivial⟩, Nat.zero_le _,trivial⟩
  all_goals simp [initialized,sp,leader]

private theorem setup_run {s : MSt} (d : Layout) (input : At s.mem base d.frame)
    {n : Nat} (count : d.frame[0]? = some n) (bound : n ≤ 8192) :
    ∃ t, Exec setup s t ∧ Control (base+2) n 6002 0 true t ∧
      Ram d t.mem n 0 [⟨d.root,[],[]⟩] := by
  have header : s.mem 524288 = n := array_read input count
  have root : s.mem 524289 = d.root := array_read input d.entry
  apply wp_exec
  simpa [setup, wp, ready, window, act, execB, li, ldI, addI, stI, plus, base, Control,
    initialized, header, root] using initialized_ram d input bound

private theorem Job.run_cons (j : Job) (t : Tactic) (ts : List Tactic) :
    run j.d.frame (t :: ts) j.used j.goals =
      match j.next t with
      | none => false
      | some (u,gs) => run j.d.frame ts u gs := by
  by_cases live : j.live = true
  · rw [j.actual live,run,Job.next,ite_eq_left live]
    cases step j.d.frame j.used j.g j.rest t <;> rfl
  · have empty : j.goals = [] := by simpa [Job.live] using live
    rw [empty,run, Job.next,ite_eq_right live]

private def verdict (s : MSt) : Nat :=
  if s.regs 6 - s.regs 7 = 0 then s.regs 3 else 0

private theorem run_loop {d : Layout} {s : MSt} {pc used : Nat} {gs : List Goal} {ts : List Tactic}
    (stream : Stream d.frame pc ts) (ctl : Control pc ts.length (sp gs) used true s)
    (ram : Ram d s.mem ts.length used gs) :
    ∃ t, Exec (.whilenz 5 body) s t ∧ At t.mem base d.frame ∧
      verdict t = (run d.frame ts used gs).toNat := by
  induction ts generalizing s pc used gs with
  | nil =>
    obtain ⟨_,_,r3,_,r5,r6,r7,_,_⟩ := ctl
    refine ⟨s,.stop r5,ram.input,?_⟩
    rw [verdict,r3,r6,r7,run]
    cases gs <;> simp [sp] <;> omega
  | cons tac ts ih =>
    obtain ⟨decoded,more⟩ := stream
    let j : Job := ⟨d,s.mem,pc,ts.length,used,gs,ram⟩
    have go : s.regs 5 ≠ 0 := by simp [ctl.2.2.2.2.1]
    obtain ⟨x,e,done,stop⟩ := Job.body_run (j := j) ⟨ctl,rfl⟩ decoded
    change ∃ t, _ ∧ _ ∧ verdict t = (run j.d.frame (tac :: ts) j.used j.goals).toNat
    rw [j.run_cons]
    cases result : j.next tac with
    | none =>
      rw [result] at done
      obtain ⟨bad,input⟩ := done
      exact ⟨_,.more go e (.stop (stop result)),input,by simp [verdict,bad]⟩
    | some pair =>
      obtain ⟨u,next⟩ := pair
      rw [result] at done
      obtain ⟨ctl',ram'⟩ := done
      obtain ⟨_,loop,out⟩ := ih more ctl' ram'
      exact ⟨_,.more go e loop,out⟩

private theorem finish_run {w : Frame} {s : MSt} (input : At s.mem base w) :
    ∃ t, Exec finish s t ∧ At t.mem base w ∧ t.mem 524287 = verdict s := by
  have save (x : Nat) : At (upd s.mem 524287 x) base w := At_upd_out input (.inl (by decide))
  apply wp_exec
  simp [finish, wp, ready, window, act, execB, subI, nop, li, stI, verdict, save]
  split <;> simp_all

/-- Total execution on every structurally framed job. The packed frame
survives, and the returned word is exactly the packed checker's bit. -/
theorem run_frame {w : Frame} {s : MSt} (framed : Framed w) (input : At s.mem base w) :
    ∃ t, Exec program s t ∧ At t.mem base w ∧ t.mem 524287 = (check w).toNat := by
  obtain ⟨⟨P,root,arena,entry,valid⟩,ts,decoded⟩ := framed
  let d : Layout := ⟨w,P,root,arena,entry,valid⟩
  obtain ⟨count,bound,stream⟩ := script_stream decoded
  obtain ⟨_,start,ctl,ram⟩ := setup_run d input count bound
  obtain ⟨_,loop,saved,bit⟩ := run_loop (d := d) (gs := [⟨root,[],[]⟩]) stream ctl ram
  obtain ⟨_,store,frame,out⟩ := finish_run saved
  rw [check,entry,decoded]
  exact ⟨_,start.join (.seq loop store),frame,out.trans bit⟩

end FormLang.Stage2.LogicGuest
