import FormLang.Stage2.TermGuestAction
import FormLang.Stage2.TermRewriteGuest
import FormLang.Stage2.TermSweepGuest

/-!
# The complete metered term guest loop

Induct on the count in the initial frame, *not* a successful heap trace.
The interner, recursive calls, reindexing and compaction are instantiated
here. No local cut, termination or verdict is a premise. If execution is
not proved through halt, a concrete oversize register is exhibited on a
reached prefix of the natural-number program.
-/
namespace FormLang.Stage2.TermGuest
open TermMemo TermHeap

/-- `failed` includes the number of already committed rows in a prefix of
this very input. Failure can happen during the sweep *after* a commit.
It need not imply that the abstract kernel rejects. -/
inductive Loop (s : St) (w : World) (r : Regs) (pc stop fuel n : Nat) : Prop where
  | failed {t i} : Run B.read s B.reject t → i ≤ n → t.regs R.globals ≤ 16384 →
      t.regs R.globals = r.globals + (TermKernel.commits (pairs w.mem pc i)).length →
      Loop s w r pc stop fuel n
  | wide : Overflow B.read s → Loop s w r pc stop fuel n
  | success {t v q left} : Run B.read s [] t → Trace stop pc w r fuel v q left →
      q.globals ≠ 0 → q.ctx = 50000 → q.sp = 100000 →
      t.mem = (put2 v 524286 q.globals 1).mem → Loop s w r pc stop fuel n

variable {s : St} {w : World} {σ : TermKernel.State} {d pc stop fuel : Nat}

private theorem committed {u r q op arg c} (a : Action w r op arg u q c) :
    q.globals = r.globals + (TermKernel.emitted op).length := by
  cases a with
  | @commit kind => cases kind <;> rfl
  | _ => rfl

private theorem reject_now {n} (h : AtRead s w (regs σ) pc stop fuel)
    (layout : Layout w σ d) (bad : Rejected B.read s) : Loop s w (regs σ) pc stop fuel n := by
  obtain ⟨_,run,g⟩ := bad
  have count := g.trans h.globals
  exact .failed run (Nat.zero_le _) (count.symm ▸ layout.globalCap) count

/-- Every read state reached by induction uses the layout obtained from
*that* action and optional sweep, and the remaining guest fuel. -/
theorem AtRead.loop (h : AtRead s w (regs σ) pc stop fuel) (layout : Layout w σ d)
    (n : Nat) (span : stop = pc + 2*n) (lo : 524288 ≤ pc) (hi : stop ≤ 1600000) :
    Loop s w (regs σ) pc stop fuel n := by
  induction n generalizing s w σ d pc fuel with
  | zero =>
    have eq : pc = stop := by omega
    subst pc
    rcases h.finish with bad|⟨nz,ctx,sp,t,run,mem⟩
    · exact reject_now h layout ⟨_,bad,rfl⟩
    · exact .success run .done nz ctx sp mem
  | succ n ih =>
    have more : pc ≠ stop := by omega
    by_cases cap : σ.sp ≤ 524282
    · rcases h.action callCut layout more cap with bad|wide|⟨t,u,q,c,run,act,paid,out⟩
      · exact reject_now h layout bad
      · exact .wide wide
      obtain ⟨τ,ok,eq,now,frame,_⟩ := act.refines layout cap
      subst q
      have inc := committed act
      rcases boundary_run sweep out now act ok with ⟨_,bad,g⟩|⟨a,v,next,move,edge,read⟩
      · have count := g.trans out.globals
        refine .failed (run.trans bad) (Nat.succ_le_succ (Nat.zero_le _))
          (count.symm ▸ now.globalCap) ?_
        rw [pairs,TermKernel.commits,pairs,show TermKernel.commits [] = [] from rfl,List.append_nil]
        exact count.trans inc
      obtain ⟨_,valid,same⟩ := edge.resume ok now
      have path := run.trans move
      have tail := ih read valid (by omega) (by omega)
      cases tail with
      | @failed y i fail bound lim count =>
        refine .failed (path.trans fail) (Nat.succ_le_succ bound) lim ?_
        rw [(frame.trans same).pairs (by omega) (by omega)] at count
        rw [pairs,TermKernel.commits,List.length_append,count,inc,Nat.add_assoc]
      | wide wide =>
        obtain ⟨_,_,_,reach,big⟩ := wide
        exact .wide ⟨_,_,_,path.trans reach,big⟩
      | success done trace nz ctx sp mem =>
        exact .success (path.trans done) (.pair more cap act paid edge trace) nz ctx sp mem
    · have full : s.regs R.sp > 524282 := by rw [h.sp]; exact Nat.lt_of_not_ge cap
      have ne : s.regs R.pc ≠ s.regs R.endPC := by rw [h.pc,h.stop]; exact more
      exact reject_now h layout ⟨s,.no (decide_eq_false (fun ne => ne h.k))
        (.no (decide_eq_false ne) (.yes (decide_eq_true full) .refl)),rfl⟩

/-- A rejection is a published zero flag with a one-based declaration
number. Acceptance supplies the *whole* physical heap and budget. -/
def Verdict (m t : Mem) : Prop :=
  (t 524287 = 0 ∧ t 524286 ≤ 16385 ∧ ∃ i, i ≤ m 524288 ∧
    t 524286 = (TermKernel.commits (pairs m 524289 i)).length + 1) ∨
  ∃ u left, Accept m u left ∧ t = u.mem

theorem execute (s : St) : Overflow B.entry s ∨ ∃ t, Run B.entry s [] t ∧ Verdict s.mem t.mem := by
  by_cases cap : s.mem 524288 ≤ (profile s.mem).limit
  · obtain ⟨t,enter,read,_,_⟩ := boot_run s cap
    have limit := endPC_bound cap
    have span : endPC s.mem = 524289 + 2*s.mem 524288 := by unfold endPC; omega
    cases read.loop (Layout.boot s.mem) (s.mem 524288) span (by decide) limit with
    | @failed y i run le bound count =>
      refine .inr ⟨_,enter.trans (run.trans (reject_run y)),.inl ⟨rfl,?_,i,le,?_⟩⟩
      · exact Nat.succ_le_succ bound
      · change y.regs R.globals+1 = _
        rw [(boot_input s.mem).pairs (by decide : 524288 ≤ 524289) (by omega)] at count
        change y.regs R.globals = 0 + _ at count
        rw [Nat.zero_add] at count
        exact congrArg (·+1) count
    | wide wide =>
      obtain ⟨_,_,_,reach,big⟩ := wide
      exact .inl ⟨_,_,_,enter.trans reach,big⟩
    | success run trace nz ctx sp mem =>
      exact .inr ⟨_,enter.trans run,.inr ⟨_,_,.success cap trace nz ctx sp,mem⟩⟩
  · obtain ⟨y,run,_,g⟩ := oversized s (Nat.lt_of_not_ge cap)
    refine .inr ⟨_,run.trans (reject_run y),.inl ⟨rfl,?_,0,Nat.zero_le _,?_⟩⟩
    · change y.regs R.globals+1 ≤ 16385; omega
    · exact congrArg (·+1) g

end FormLang.Stage2.TermGuest
