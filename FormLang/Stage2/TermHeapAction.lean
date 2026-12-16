import FormLang.Stage2.TermHeapPush

/-!
# Successful word actions of `bootstrap/term.form`

`Action` begins immediately after the common `read` watermark guard.
Its indices are op, arg, output memory, output registers and charge. A
commit ends just before the optional collection. All operands are actual
loads. `Kind.opcode` ranges over exactly 7 and 8. The trace contains no
kernel state or syntax, and in particular cannot supply its own answer to
the equality tests at `apply` or `compare`.
-/
namespace FormLang.Stage2.TermHeap
open TermMemo TermCompact TermKernel

def Regs.push (r : Regs) := {r with sp := r.sp+2}
def Regs.enter (r : Regs) := {r with sp := r.sp-2, floor := r.sp-2, ctx := r.ctx+3}
def Regs.exit (r : Regs) (m : Mem) := {r with ctx := r.ctx-3, floor := m (r.ctx-3)}
def Regs.applied (r : Regs) := {r with sp := r.sp-2}
def Regs.committed (r : Regs) := {r with globals := r.globals+1, sp := r.floor}

def levelAt (m : Mem) (p : Nat) := m (m (p+1)+1)

def copyGlobal (s : World) (sp i : Nat) : World :=
  let p := 9998+i+i
  put2 s sp (s.mem p) (s.mem (p+1))

def opened (s : World) (r : Regs) : World :=
  let p := r.sp-2
  put3Low s r.ctx r.floor (s.mem p) (levelAt s.mem p)

def closeJob (m : Mem) (r : Regs) (tag : Nat) :=
  Job.intern ⟨tag,m (r.ctx-3+1),m r.floor⟩

def sortCont (arg : Nat) : Cont := ⟨1,0,arg,0⟩

def piCont (m : Mem) (r : Regs) :=
  let v := levelAt m r.floor
  let u := m (r.ctx-3+2)
  sortCont (if v = 0 then v else if v ≥ u then v else u)

def commitWords (s : World) (g : Nat) : World :=
  put2 s (10000+g+g) (s.mem 100002) (s.mem 100000)

inductive Action (s : World) (r : Regs) : Nat → Nat → World → Regs → Nat → Prop where
  | sort {i u k} : i ≤ 31 → Push s r.sp (sortCont (i+1)) (.intern ⟨0,i,0⟩) u k →
      Action s r 0 i u r.push k
  | localVar {i u k} : i ≠ 0 → i ≤ 8192 → 50000 ≤ localSlot r.ctx i →
      Push s r.sp ⟨2,r.ctx,i,0⟩ (.intern ⟨1,i,0⟩) u k → Action s r 1 i u r.push k
  | global {i} : i ≠ 0 → i ≤ r.globals → Action s r 2 i (copyGlobal s r.sp i) r.push 0
  | bind : r.floor+2 ≤ r.sp → r.ctx < 74576 → s.mem (s.mem (r.sp-2+1)) = 0 →
      Action s r 3 0 (opened s r) r.enter 0
  | pi {u k} : r.ctx ≠ 50000 → r.sp = r.floor+2 → s.mem (s.mem (r.floor+1)) = 0 →
      Push s r.floor (piCont s.mem r) (closeJob s.mem r 2) u k →
      Action s r 4 0 u (r.exit s.mem) k
  | lam {u k} : r.ctx ≠ 50000 → r.sp = r.floor+2 →
      Push s r.floor ⟨3,r.ctx-3,0,0⟩ (closeJob s.mem r 3) u k →
      Action s r 5 0 u (r.exit s.mem) k
  | app {p u k lift} : r.floor+4 ≤ r.sp → p = r.sp-4 → s.mem (s.mem (p+1)) = 2 →
      s.mem (s.mem (p+1)+1) = s.mem (p+3) → lift < 2^64 →
      Push s p ⟨4,0,0,lift⟩ (.intern ⟨4,s.mem p,s.mem (p+2)⟩) u k →
      Action s r 6 0 u r.applied k
  | commit {kind : Kind} : r.ctx = 50000 → r.sp = 100004 → r.globals < 16384 →
      s.mem (s.mem 100001) = 0 → (kind = .thm → s.mem (s.mem 100001+1) = 0) →
      s.mem 100000 = s.mem 100003 →
      Action s r kind.opcode 0 (commitWords s r.globals) r.committed 0

/-- The resulting state, including the decoded declarations and expanded
terms, is an output, not an input, of the correspondence theorem. -/
def Reflects (s : World) (σ : State) (op arg : Nat) (u : World) (r : Regs) (d : Nat) :=
  ∃ τ, step d σ op arg = some τ ∧ regs τ = r ∧ Layout u τ d ∧
    InputSame s u ∧ u.mem 9902 = s.mem 9902

variable {s u : World} {σ τ : State} {i d k op arg p h : Nat} {r : Regs}

theorem Writes.reflects (w : Writes s u p h d) (lo : 9902 < p) (hi : h ≤ 524288)
    (next : step d σ op arg = some τ) (out : regs τ = r) (done : Layout u τ d) :
    Reflects s σ op arg u r d := ⟨τ,next,out,done,w.input hi,w.watermark lo⟩

theorem regs_push (σ : State) (e : Entry) : regs (σ.push e) = (regs σ).push := by
  simp [regs,State.push,Regs.push,State.sp,State.floor,Nat.mul_add,Nat.add_assoc]

private theorem push_action {e n} (h : Layout s σ d) (cap : σ.sp ≤ 524282)
    (w : Writes s u σ.sp (σ.sp+2) n) (cell : Cells u σ.sp e)
    (next : TermKernel.dispatch n σ op arg = some (σ.push e)) :
    Reflects s σ op arg u (regs σ).push n := by
  have := sp_min σ
  exact w.reflects (by omega) (by omega) (step_iff.mpr ⟨cap,next⟩) (regs_push _ _)
    (h.push cap w cell)

theorem sort_action (h : Layout s σ d) (cap : σ.sp ≤ 524282) (small : i ≤ 31)
    (path : Push s σ.sp (sortCont (i+1)) (.intern ⟨0,i,0⟩) u k) :
    Reflects s σ 0 i u (regs σ).push (d+k) := by
  have next : Admissible s.len (.intern ⟨0,i+1,0⟩) := by simp [Admissible]; omega
  have result := path.returns h.ready (sp_min _) cap (by simp [Admissible]; omega) next
    (fun _ _ _ => rfl)
  exact push_action (e := ⟨.sort i,.sort (i+1)⟩) h cap result.toWrites
    ⟨(result.term.make .sort).rep,(result.type.make .sort).rep⟩ (by simp [TermKernel.dispatch,small])

theorem local_action (h : Layout s σ d) (cap : σ.sp ≤ 524282) (nz : i ≠ 0)
    (small : i ≤ 8192) (inside : 50000 ≤ localSlot (context σ.binders) i)
    (path : Push s σ.sp ⟨2,context σ.binders,i,0⟩ (.intern ⟨1,i,0⟩) u k) :
    Reflects s σ 1 i u (regs σ).push (d+k) := by
  cases i with
  | zero => contradiction
  | succ i =>
    have lt : i < σ.binders.length := by unfold localSlot context at inside; omega
    obtain ⟨b,hit,dom⟩ := h.frames.localAt lt
    let p := localSlot (context σ.binders) (i+1)+1
    have low : 9902 ≤ p ∧ p < 75000 := by
      have := h.depth
      unfold p localSlot context; unfold localSlot context at inside; omega
    have next : Admissible s.len (.rewrite ⟨s.mem p,0,0,i+1⟩) :=
      ⟨dom.ptr,.inl rfl,by simp,by dsimp only; omega⟩
    have result := path.returns h.ready (sp_min _) cap (by simp [Admissible]; omega) next
      (by
        intro t old same
        change some (Job.rewrite ⟨t.mem p,0,0,i+1⟩) = _
        rw [same p (.inl low) (by have := sp_min σ; omega)])
    have lifted := result.type.shift ((dom.stored h.ready.heap).old result.toOld)
    exact push_action (e := ⟨.var (i+1),b.domain.shift (i+1) 0⟩) h cap result.toWrites
      ⟨(result.term.make .var).rep,lifted.rep⟩ (by simp [TermKernel.dispatch,small,hit])

theorem global_action (h : Layout s σ d) (cap : σ.sp ≤ 524282) (nz : i ≠ 0)
    (le : i ≤ σ.globals.length) : Reflects s σ 2 i (copyGlobal s σ.sp i) (regs σ).push d := by
  cases i with
  | zero => contradiction
  | succ i =>
    have hit : σ.globals[i]? = some σ.globals[i] := List.getElem?_eq_getElem le
    have cell := h.globals hit
    have lo := sp_min σ
    unfold copyGlobal; dsimp only
    rw [show 9998+(i+1)+(i+1) = root (i+i) by unfold root; omega]
    have w := put2_writes h.ready (.inr (show 100000 ≤ σ.sp ∧ σ.sp < 1600000 by omega))
      (.inr (by omega)) (s.mem (root (i+i))) (s.mem (root (i+i)+1))
    exact push_action (e := ⟨σ.globals[i].witness,σ.globals[i].target⟩) h cap w
      (put2_cells w cell.term cell.type) (by simp [TermKernel.dispatch,hit])

end FormLang.Stage2.TermHeap
