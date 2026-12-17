import FormLang.Stage2.TermGuest

/-!
# The last commit cannot report a further declaration

A rejected arbitrary action tape reports one plus the commits in a prefix.
That alone permits a one-past-the-end index. On a tape ending in a commit,
the boundary skips collection at the last pair, and the restored stacks and
positive global count force `finish` to succeed. Earlier collections can
still reject, but there is then at least one commit left to report.
-/
namespace FormLang.Stage2.HostedCompile.Blame
open TermGuest TermHeap TermMemo

private inductive Closing : List Nat → Prop where
  | last {op : Nat} : op = 7 ∨ op = 8 → Closing [op,0]
  | more {op arg : Nat} {ws : List Nat} : Closing ws → Closing (op :: arg :: ws)

private theorem closing {pre : List Nat} {n : Nat} (k : TermKernel.Kind)
    (len : pre.length = 2*n) : Closing (pre ++ [k.opcode,0]) := by
  induction n generalizing pre with
  | zero =>
    rw [List.eq_nil_of_length_eq_zero len,List.nil_append]
    exact .last (by cases k <;> decide)
  | succ n ih =>
    match pre with
    | [] | [_] => simp at len <;> omega
    | _ :: _ :: rest =>
      simp only [List.length_cons] at len
      exact .more (ih (by omega))

private theorem Closing.positive {ws : List Nat} (endPair : Closing ws) :
    0 < (TermKernel.commits ws).length := by
  induction endPair with
  | last op => rcases op with rfl|rfl <;> decide
  | more _ ih => rw [TermKernel.commits,List.length_append]; omega

private theorem Closing.step {op arg : Nat} {ws : List Nat} (endPair : Closing (op :: arg :: ws)) :
    (7 ≤ op ∧ ws = []) ∨ Closing ws := by
  cases endPair with
  | last h => exact .inl ⟨by omega,rfl⟩
  | more h => exact .inr h

private def Bounded (p : Cursor) (s : St) (n : Nat) :=
  Overflow p s ∨ ∃ t, Run p s [] t ∧
    (t.mem 524287 ≠ 1 → 0 < t.mem 524286 ∧ t.mem 524286 ≤ n)

variable {p q : Cursor} {s t : St} {w u : World} {r a : Regs} {σ τ : TermKernel.State}
  {pc stop d fuel n op arg cost : Nat}

private theorem Bounded.pre (run : Run p s q t) (rest : Bounded q t n) : Bounded p s n := by
  rcases rest with ⟨_,_,_,path,wide⟩|⟨_,path,post⟩
  · exact .inl ⟨_,_,_,run.trans path,wide⟩
  exact .inr ⟨_,run.trans path,post⟩

private theorem Bounded.reject (bad : Rejected p s) (lt : s.regs R.globals < n) : Bounded p s n := by
  obtain ⟨t,path,eq⟩ := bad
  refine .inr ⟨_,path.trans (reject_run t),fun _ => ?_⟩
  change 0 < t.regs R.globals+1 ∧ t.regs R.globals+1 ≤ n
  omega

private theorem committed (act : Action w r op arg u a cost) :
    a.globals = r.globals + (TermKernel.emitted op).length := by
  cases act with
  | @commit kind => cases kind <;> rfl
  | _ => rfl

private theorem finish (h : AtRead t u (regs τ) stop stop fuel)
    (act : Action w r op arg u a cost) (large : 7 ≤ op)
    (ok : TermKernel.step d σ op arg = some τ) : Bounded (afterOp op) t n := by
  have atEnd := h.pc.trans h.stop.symm
  have skip : Run (afterOp op) t B.read t := by
    rw [afterOp,ite_eq_right (Nat.not_lt.mpr large)]
    by_cases low : t.regs R.heap < t.mem 9902
    · exact .yes (decide_eq_true low) .refl
    exact .no (decide_eq_false low) (.yes (decide_eq_true atEnd) .refl)
  obtain ⟨k,rfl,rfl⟩ : ∃ k : TermKernel.Kind, op = k.opcode ∧ arg = 0 := by
    cases act <;> first | omega | exact ⟨_,rfl,rfl⟩
  obtain ⟨_,_,_,_,_,_,_,_,rfl⟩ := TermKernel.commit_iff.mp ok
  have nz : t.regs R.globals ≠ 0 := by rw [h.globals]; simp [regs]
  have ctx : t.regs R.ctx = 50000 := h.ctx
  have sp : t.regs R.sp = 100000 := h.sp
  have done : Run B.read t [] (writeOut t (t.regs R.globals) 1) :=
    .no (decide_eq_false (fun ne => ne h.k)) (.yes (decide_eq_true atEnd)
      (.no (decide_eq_false nz) (.no (decide_eq_false (fun ne => ne ctx))
        (.no (decide_eq_false (fun ne => ne sp)) (.store (.store (.jump .refl)))))))
  exact .inr ⟨_,skip.trans done,fun bad => (bad rfl).elim⟩

private theorem loop (h : AtRead s w (regs σ) pc stop fuel) (layout : Layout w σ d)
    (n : Nat) (span : stop = pc + 2*n) (lo : 524288 ≤ pc) (hi : stop ≤ 1600000)
    (endPair : Closing (pairs w.mem pc n)) :
    Bounded B.read s ((regs σ).globals + (TermKernel.commits (pairs w.mem pc n)).length) := by
  induction n generalizing s w σ d pc fuel with
  | zero => cases endPair
  | succ n ih =>
    rw [pairs] at endPair ⊢
    have lt := Nat.lt_of_le_of_lt (Nat.le_of_eq h.globals) (Nat.lt_add_of_pos_right endPair.positive)
    have more : pc ≠ stop := by omega
    by_cases cap : σ.sp ≤ 524282
    · rcases h.action callCut layout more cap with bad|wide|⟨t,u,a,c,run,act,_,out⟩
      · exact Bounded.reject bad lt
      · exact .inl wide
      obtain ⟨τ,ok,eq,now,frame,_⟩ := act.refines layout cap
      subst a
      apply Bounded.pre run
      rcases endPair.step with ⟨large,last⟩|tail
      · have len := congrArg List.length last
        rw [pairs_length,List.length_nil] at len
        rw [show pc+2 = stop by omega] at out
        exact finish out act large ok
      rw [TermKernel.commits,List.length_append,← Nat.add_assoc,← committed act]
      rcases boundary_run sweep out now act ok with bad|⟨y,v,next,move,edge,read⟩
      · apply Bounded.reject bad
        rw [out.globals]
        exact Nat.lt_add_of_pos_right tail.positive
      obtain ⟨_,valid,same⟩ := edge.resume ok now
      have intact := (frame.trans same).pairs (pc := pc+2) (n := n) (by omega) (by omega)
      rw [← intact] at tail ⊢
      exact Bounded.pre move (ih read valid (by omega) (by omega) tail)
    · have full : s.regs R.sp > 524282 := by rw [h.sp]; exact Nat.lt_of_not_ge cap
      have ne : s.regs R.pc ≠ s.regs R.endPC := by rw [h.pc,h.stop]; exact more
      exact Bounded.reject ⟨s,.no (decide_eq_false (fun ne => ne h.k))
        (.no (decide_eq_false ne) (.yes (decide_eq_true full) .refl)),rfl⟩ lt

private theorem entry (s : St) {pre : List Nat} {k : TermKernel.Kind}
    (last : (words s.mem).tail = pre ++ [k.opcode,0]) :
    Bounded B.entry s (TermKernel.commits (words s.mem).tail).length := by
  rw [words,List.tail_cons] at last ⊢
  have len := congrArg List.length last
  rw [pairs_length,List.length_append,List.length_cons,List.length_cons,List.length_nil] at len
  have endPair : Closing (pairs s.mem 524289 (s.mem 524288)) := by
    rw [last]; exact closing (n := s.mem 524288 - 1) k (by omega)
  by_cases cap : s.mem 524288 ≤ (profile s.mem).limit
  · obtain ⟨_,enter,read,_,_⟩ := boot_run s cap
    have hi := endPC_bound cap
    have span : endPC s.mem = 524289 + 2*s.mem 524288 := by unfold endPC; omega
    have same : pairs (boot s.mem).mem 524289 (s.mem 524288) = pairs s.mem 524289 (s.mem 524288) :=
      (boot_input s.mem).pairs (by decide) (by omega)
    rw [← same] at endPair ⊢
    have result := loop read (Layout.boot s.mem) _ span (by decide) hi endPair
    rw [show (regs TermKernel.initial).globals = 0 from rfl,Nat.zero_add] at result
    exact Bounded.pre enter result
  obtain ⟨t,run,_,zero⟩ := oversized s (Nat.lt_of_not_ge cap)
  exact Bounded.pre run (Bounded.reject ⟨t,.refl,rfl⟩ (by rw [zero]; exact endPair.positive))

open LinuxExec (Window State Entry Steps view returnIP verified_named)
open LinuxSeed (verify address imageBase verify_iff)

/-- The verified slot 11 call reports a real declaration, provided the
counted tape ends in a commit. The actual slot 10 publication establishes
that property separately, without assuming any successful checker result. -/
theorem term_index {bs : Artifact.Bytes} {win : Window} {x y : State} {start steps : Nat}
    (ok : verify bs = true) (initial : Entry win x) (safe : Safe win x)
    (addr : address bs 11 = some (imageBase+start))
    (run : Steps bs win.env start x returnIP y steps)
    {pre : List Nat} {k : TermKernel.Kind}
    (last : (words (view win x).mem).tail = pre ++ [k.opcode,0])
    (bad : (view win y).mem 524287 ≠ 1) :
    0 < (view win y).mem 524286 ∧
      (view win y).mem 524286 ≤ (TermKernel.commits (words (view win x).mem).tail).length := by
  obtain ⟨out,⟨_,path⟩,bound⟩ := (entry (NamedScalar.view 21 (view win x)) last).resolve_left
    (no_overflow ok initial safe)
  obtain ⟨a,_,z,t,addr',exec,post,eq,_⟩ := verified_named ok listed rfl (by decide)
    (verified_code ok).1 initial path safe
  have same : a = start := Nat.add_left_cancel (Option.some.inj (addr'.symm.trans addr))
  subst a
  obtain ⟨_,_,file⟩ := verify_iff.mp ok
  obtain ⟨_,rfl,_⟩ := exec.boundary_unique file (.inl rfl) run (.inl rfl)
  have mem : t.mem = out.mem := congrArg NamedScalar.State.mem eq
  have agreed (i : Nat) (hi : i < LinuxSeed.guestWords) : (view win z).mem i = out.mem i :=
    (post.ram i hi).trans (congrFun mem i)
  rw [agreed _ (by decide)] at bad ⊢
  exact bound bad

end FormLang.Stage2.HostedCompile.Blame
