import FormLang.Stage2.TermRewriteGuestStack
import FormLang.Stage2.TermInternerGuest

/-!
# Reflect concrete term guest calls

Induction on remaining guest fuel covers the entire recursive control
flow, including beta re-entry into `rewrite` from the final `intern` of a
miss. The inductive calls require neither a prediction of success nor an
assumption on returned pointers or tags. The external `Fits` obligations
of `TermHeap.Call.tail` become actual reachable register overflows when
false. This is a named-program result, not a bound on machine arithmetic.
-/
namespace FormLang.Stage2.TermGuest
open TermMemo hiding Run Saved
open TermHeap

namespace Rewrite
variable {s t : St} {w : World} {p : Cursor} {d c k : Nat} {j i : Job} {x : Key}

private def Failure (p : Cursor) (s : St) := Rejected p s ∨ Overflow p s

private def Below (n : Nat) : Prop := ∀ {s : St} {w : World} {j : Job} {d : Nat},
  s.regs R.fuel < n → Loaded s w → Ready w d → Admissible w.len j → Arguments s j →
  s.regs R.op ≠ 9 → 1600000 ≤ s.regs R.k → s.regs R.k ≤ 2500100 →
  Failure (atJob j) s ∨ Completed s w j

/-- Earlier children may already have returned before this visit. The
original charge alone suffices for a strict decrease in guest fuel. -/
private theorem Visit.invoke (h : Visit p s w j t k c) (ih : Below (s.regs R.fuel))
    (op : s.regs R.op ≠ 9) (paid : 0 < c) (ready : Ready w d) (ok : Admissible w.len j)
    (base : 1600000 ≤ k) (top : k ≤ 2500100) :
    Failure p s ∨ ∃ v u r e, Edge p s B.result v k (c+e) ∧ Loaded v u ∧ v.regs R.node = r ∧
      Call k w j u r e ∧ Returned k w j u r (d+e) := by
  have lt : t.regs R.fuel < s.regs R.fuel := by have := h.fuel; omega
  rcases ih lt h.loaded ready ok h.args (by rw [h.op]; exact op)
      (by rw [h.top]; exact base) (by rw [h.top]; exact top) with
    (⟨v,run,same⟩ | ⟨q,v,a,run,big⟩) | ⟨v,u,r,e,run,loaded,keep,node,fuel,call⟩
  · exact .inl (.inl ⟨v,h.path.trans run,same.trans h.globals⟩)
  · exact .inl (.inr ⟨q,v,a,h.path.trans run,big⟩)
  · rw [h.top] at call
    have edge : Edge (atJob j) t B.result v k e :=
      ⟨run,⟨⟨keep.pc,keep.stop,keep.sp,keep.floor,keep.ctx,keep.globals,
        keep.k.trans h.top⟩,keep.op,keep.arg⟩,fuel⟩
    exact .inr ⟨v,u,r,e,h.toEdge.trans edge,loaded,node,call,call.returns ready ok base top⟩

private theorem Visit.overflow (h : Visit p s w j t k c) (large : ¬ Fits j) : Overflow p s := by
  cases j with
  | intern tr =>
    refine ⟨B.intern,t,R.a,h.path,?_⟩
    rw [h.args.2.1]; exact Nat.le_of_not_lt large
  | rewrite x =>
    refine ⟨B.rewrite,t,R.lift,h.path,?_⟩
    rw [h.args.2.2.2]; exact Nat.le_of_not_lt large

private theorem tail (ih : Below (s.regs R.fuel)) (ready : Ready w d) (ok : Admissible w.len j)
    (op : s.regs R.op ≠ 9) (base : 1600000 ≤ s.regs R.k) (top : s.regs R.k ≤ 2500100)
    (via : route w.mem (s.regs R.lift) j = .tail i)
    (h : Visit (atJob j) s w i t (s.regs R.k) 1) :
    Failure (atJob j) s ∨ Completed s w j := by
  by_cases fits : Fits i
  · rcases h.invoke ih op (by decide) ready (ok.tail ready.heap via fits) base top with
      bad | ⟨v,u,r,e,edge,loaded,node,call,_⟩
    · exact .inl bad
    · exact .inr ⟨v,u,r,e+1,edge.path,loaded,edge.restore,node,
        by rw [Nat.add_comm e]; exact edge.fuel, .tail via fits call⟩
  · exact .inl (.inr (h.overflow fits))

/-- Only continuation RAM changes on each push. This also keeps the
index chains, since their footprints are outside the continuation region. -/
private theorem stackReady (ready : Ready w d) {m : Mem}
    (keep : ∀ a, a < 1600000 ∨ 2500100 ≤ a → m a = w.mem a) :
    Ready {w with mem := m} d := by
  have other : Other 1600000 w {w with mem := m} := .stack keep
  exact ⟨ready.heap.same other.toOld rfl,
    ready.chains.same rfl (fun _ i => keep _ (by have := i.range; omega)),
    ready.memo.other (paid_stable _) other⟩

/-- Resume a miss by consuming the three returned states in order. In
particular the second and third requests use their actual restored words.
`Call.returns` protects the live stack prefixes for the respective pops. -/
private theorem miss (ih : Below (s.regs R.fuel)) (ready : Ready w d) (ok : x.Valid w.len)
    (op : s.regs R.op ≠ 9) (room : Room (s.regs R.k))
    (via : route w.mem (s.regs R.lift) (.rewrite x) = .memo) (absent : lookup w.mem x = none)
    (h : Visit B.rewrite s (descend w (s.regs R.k) x)
      (leftJob (save w.mem (s.regs R.k) x) x) t (s.regs R.k+12) 1) :
    Failure B.rewrite s ∨ Completed s w (.rewrite x) := by
  let k := s.regs R.k
  have lo := room.base
  have hi := room.bound
  have args := pair_args ready.heap ok via
  have pushed : Ready (descend w k x) d :=
    stackReady ready fun _ away => save_frame _ _ (by omega)
  have input : Admissible (descend w k x).len (leftJob (save w.mem k x) x) := by
    rw [leftJob,save_left w.mem room ok.node]; exact args.left
  rcases h.invoke ih op (by decide) pushed input (by omega) (by omega) with
    bad | ⟨l,t',a,c,left,lt,la,cl,postL⟩
  · exact .inl bad
  obtain ⟨tag5,tag,rhs⟩ := left_restore room ok.node postL.keeps
  obtain ⟨_,rightVisit⟩ := left.onLeft lt la tag5
  have advanced : Ready (advance t' k a) (d+c) :=
    stackReady postL.ready fun _ away => left_frame _ _ (by omega)
  have rightArg : Admissible (advance t' k a).len (.rewrite (resumeRight t'.mem (k+12))) := by
    rw [rhs]; exact args.right.mono postL.grow
  rcases rightVisit.invoke ih op (by omega) advanced rightArg (by omega) (by omega) with
    bad | ⟨q,u,b,e,right,qt,qb,cq,postR⟩
  · exact .inl bad
  obtain ⟨tag6,tr⟩ := right_restore b room postR.keeps
  obtain ⟨_,joinVisit⟩ := right.onRight qt qb tag6
  have build : Admissible u.len (.intern (rightDone u.mem (k+9) b)) := by
    rw [tr,tag]
    exact args.join (postL.result.erase.ptr.mono postR.grow) postR.result.erase.ptr
  rcases joinVisit.invoke ih op (by omega) postR.ready build (by omega) (by omega) with
    bad | ⟨i,v,r,f,join,it,ir,ci,postI⟩
  · exact .inl bad
  obtain ⟨_,_,_,_,tag7,_⟩ := nested_return b r room ok.node postL.keeps postR.keeps postI.keeps
  obtain ⟨last,edge,out,node⟩ := join.onJoin it ir tag7
  exact .inr ⟨last,finish v k r,r,c+e+f+1,edge.path,out,edge.restore,node,
    by have := edge.fuel; omega, .miss via absent room.guard cl cq ci⟩

private theorem belowFuel (intern : InternerCut) (n : Nat) : Below n := by
  induction n with
  | zero =>
    intro s _ _ _ lt
    exact False.elim (Nat.not_lt_zero _ lt)
  | succ n ih =>
    intro s w j d lt loaded ready ok args op base top
    have smaller : Below (s.regs R.fuel) := by
      intro _ _ _ _ bound
      exact ih (Nat.lt_of_lt_of_le bound (Nat.le_of_lt_succ lt))
    cases next intern loaded ready ok args op with
    | reject bad => exact .inl (.inl bad)
    | done yes => exact .inr yes
    | tail via visit => exact tail smaller ready ok op base top via visit
    | miss via absent guard visit => exact miss smaller ready ok op ⟨base,guard⟩ via absent visit

end Rewrite

/-- A concrete prefix to rejection, to an oversized register, or to a
return with exactly the `TermHeap.Call` charge, memory and register frame. -/
theorem calls (intern : InternerCut) : CallCut := by
  intro s w j d loaded ready ok args op base top
  rcases Rewrite.belowFuel intern _ (Nat.lt_succ_self _) loaded ready ok args op base top with
    (bad | big) | done
  · exact .inl bad
  · exact .inr (.inl big)
  · exact .inr (.inr done)

/-- Discharge the interner boundary with the actual named-code proof. -/
theorem callCut : CallCut := calls interner

end FormLang.Stage2.TermGuest
