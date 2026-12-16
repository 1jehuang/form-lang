import FormLang.Architecture.ServiceResidentGatePost
import FormLang.Architecture.ServiceResidentRingCost
import FormLang.Architecture.ServicePilotRecurring

/-! Refine an abstract scan, keeping the actual register and memory state
rather than installing the abstract call's input. The controller tests use
the resulting CUR, not a proposed owner. The flag store precedes dispatch,
and the R13W clear follows the acknowledgement, as in the linked image. -/
namespace FormLang.Architecture.ServiceResidentWitnessElf.Scheduler
open Backend.X64 Sys.KReady Sys.KReady.Progress Sys.Kernel
open Sys.KReady.X64 (view addr)

variable {x y z : XSt} {m p i j a : Nat} {c : Call} {s : Site}

theorem Frame.count (h : Frame x y) : ServicePilotRecurring.counter y =
    ServicePilotRecurring.counter x := h.keep 0x117018 (by unfold GP; decide) (by unfold Private; decide)

private theorem table_return (t : Table x p m) (r : Returned s x y m c)
    (idx : ∃ j, j < 16 ∧ c.output.mem CUR = rec j) : Table y (c.output.mem CUR) m := by
  have keep (k : Nat) (h : 64 ≤ k) (small : k < 512) : (view y).mem k = (view x).mem k :=
    r.other _ (by unfold GP addr Sys.KReady.X64.base; omega) (by unfold addr CUR; omega)
  refine ⟨idx,t.small,r.cur,?_,?_⟩
  · intro k hk
    rw [keep _ (by unfold Sys.Kernel.rec TT; omega) (by unfold Sys.Kernel.rec TT; omega)]
    exact t.links k hk
  · intro k hk
    unfold flag; rw [keep _ (by unfold Sys.Kernel.rec TT; omega) (by unfold Sys.Kernel.rec TT; omega)]
    exact t.flags k hk

/-- Conditions at the linked CMP/BT and indexed STORE. -/
structure Guard (x : XSt) : Prop where
  found : x.r 0 = 1
  base : 64 ≤ (view x).mem CUR
  bound : (view x).mem CUR < 128
  align : (view x).mem CUR % 4 = 0
  bit : (x.r 13).testBit (owner x) = true
  set : (view x).mem ((view x).mem CUR + 64) = 1

/-- Poststate after the caller's checks through the flag clear. In addition
to the selected RBP and cleared word, retain the cursor and scaled index,
clobbered scratch registers, comparison flags, and the three cache touches.
The linked guard proof derives this state from the actual post-RET bytes. -/
def takeFlag (x : XSt) := Gate.taken x

private theorem take_at (t : Table x (rec j) m) : owner x = j := by
  rw [owner,t.cursor]; unfold Sys.Kernel.rec TT; omega

private theorem take_table (t : Table x (rec j) m) (hi : j < 16) :
    Table (takeFlag x) (rec j) (unmark m j) := by
  have cell (k : Nat) : (view (takeFlag x)).mem k =
      if k = rec j+64 then 0 else (view x).mem k := by
    have eq : addr k = addr (rec j+64) ↔ k = rec j+64 := by unfold addr; omega
    change X86.upd x.m.mem (addr ((view x).mem CUR+64)) 0 (addr k) = _
    rw [t.cursor]
    simp only [view,X86.upd,eq]
  refine ⟨t.index,unmark_bound t.small j,?_,?_,?_⟩
  · rw [cell,ite_eq_right (by unfold CUR Sys.Kernel.rec TT; omega),t.cursor]
  · intro k hk
    rw [cell,ite_eq_right (by unfold Sys.Kernel.rec TT; omega),t.links k hk]
  · intro k hk
    rw [unmark_flags t.small]; unfold flag
    rw [cell,show (view x).mem (rec k + 64) = maskFlag m k from t.flags k hk]
    have eq : rec k + 64 = rec j + 64 ↔ k = j := by unfold Sys.Kernel.rec; omega
    simp only [eq,Isa.upd]

structure Pick (x y : XSt) (m : Nat) (c : Call) : Prop where
  call : ∃ z, Returned .probe x z m c ∧ Guard z ∧ owner z = c.owner ∧ y = takeFlag z
  nonzero : m ≠ 0
  slot : c.owner < 16
  frame : Frame x y
  index : y.r 5 = c.owner
  mask : y.r 13 = m
  after : Table y (c.output.mem CUR) (unmark m c.owner)

private theorem pick_of_return (t : Table x p m) (yes : c.output.regs 20 = 1)
    (r : Returned .probe x z m c) (cur : c.output.mem CUR = rec c.owner)
    (hi : c.owner < 16) (nz : maskFlag m c.owner ≠ 0) : Pick x (takeFlag z) m c := by
  have u := table_return t r ⟨_,hi,cur⟩
  rw [cur] at u
  have eq := take_at u
  have guard : Guard z := by
    have cell := u.cursor
    refine ⟨r.rax.trans yes,?_,?_,?_,?_,?_⟩
    · rw [cell]; unfold Sys.Kernel.rec TT; omega
    · rw [cell]; unfold Sys.Kernel.rec TT; omega
    · rw [cell]; unfold Sys.Kernel.rec TT; omega
    · rw [r.mask,eq]; exact maskFlag_ne.mp nz
    · rw [cell]; exact (u.flags _ hi).trans (by have := flag_bound m c.owner; omega)
  have f : Frame z (takeFlag z) := by
    refine ⟨rfl,fun a h _ => ?_⟩
    have away : a ≠ addr ((view z).mem CUR + 64) := by
      rw [u.cursor]; unfold GP at h; unfold addr Sys.KReady.X64.base Sys.Kernel.rec TT; omega
    exact ite_eq_right away
  refine ⟨⟨_,r,guard,eq,rfl⟩,?_,hi,r.frame.trans f,eq,r.mask,?_⟩
  · intro h; simp [h,maskFlag] at nz
  · rw [cur]; exact take_table u hi

private theorem same_first {a b : Nat → Nat} {k l : Nat}
    (one : First a 64 16 i k) (two : First b 64 16 i l)
    (flags : ∀ j, j < 16 → flag a 64 j = flag b 64 j) : k = l := by
  have low (u : Nat) : candidate 16 i u < 16 := Nat.mod_lt _ (by decide)
  have f : ¬ k < l := fun lt => one.1 ((flags _ (low k)).trans (two.2 k lt))
  have g : ¬ l < k := fun lt => two.1 ((flags _ (low l)).symm.trans (one.2 l lt))
  omega

/-- Shadow flags and CUR are the entire coupling with the witness call.
Neither the rest of its memory nor any of its scratch values are copied. -/
theorem pick (t : Active x p m) (sp : x.r RSP = 0x11af90)
    (a : Invocation 16 64 p (maskFlag m) c) (yes : c.output.regs 20 = 1) :
    ∃ y, Pick x y m c := by
  obtain ⟨i,hi,rfl⟩ := t.index
  rcases a.result hi with ⟨k,_,first,price,chosen⟩ | ⟨_,_,idle⟩
  · have e := entered .probe sp
    have table := e.table t.toTable
    have eq (j : Nat) (hj : j < 16) := (a.flags j hj).trans (table.flags j hj).symm
    have hj : candidate 16 i k < 16 := Nat.mod_lt _ (by decide)
    have nz : maskFlag m (candidate 16 i k) ≠ 0 := by rw [← a.flags _ hj]; exact first.1
    obtain ⟨l,u,w,_,live,found,native⟩ := Sys.KReady.X64.selection (e.entry t.toTable hi)
      ⟨_,hj,by rw [e.off,table.flags _ hj]; exact nz⟩
    rw [e.off] at live
    obtain rfl := same_first first live eq
    have actual : Returned .probe x (exec1 .ret w) m c := by
      apply finish (u := u) e sp t.mask _ (found.1.trans yes.symm) (found.2.1.trans chosen.cur.symm)
      rw [Call.hit_probes price,price]; exact native
    refine ⟨_,pick_of_return t.toTable yes actual ?_ ?_ ?_⟩
    · rw [chosen.owner]; exact chosen.cur
    · rw [chosen.owner]; exact hj
    · rw [chosen.owner]; exact nz
  · have := idle.1; omega

structure Miss (x y : XSt) (m : Nat) (c : Call) : Prop where
  call : Returned .idle x y m c
  zero : m = 0
  result : y.r 0 = 0
  after : Table y (c.output.mem CUR) 0

theorem miss (t : Active x p m) (sp : x.r RSP = 0x11af90)
    (a : Invocation 16 64 p (maskFlag m) c) (no : c.output.regs 20 = 0) :
    ∃ y, Miss x y m c := by
  obtain ⟨i,hi,rfl⟩ := t.index
  rcases a.result hi with ⟨_,_,_,_,chosen⟩ | ⟨empty,price,idle⟩
  · have := chosen.1; omega
  have e := entered .idle sp
  have table := e.table t.toTable
  have zero : m = 0 := by
    apply Classical.byContradiction
    intro nz
    have h := (Nat.log2_lt nz).mpr t.small
    exact (maskFlag_ne.mpr (Nat.testBit_log2 nz)) (empty _ h)
  obtain ⟨u,w,done,native,_⟩ := Sys.KReady.X64.no_ready (e.entry t.toTable hi)
    (by intro j hj; rw [e.off,table.flags _ hj,empty _ hj])
  have cur : c.output.mem CUR = rec i := by rw [idle.2.2,a.cur]
  have actual : Returned .idle x (exec1 .ret w) m c := by
    apply finish (u := u) e sp t.mask _ (done.1.trans no.symm)
      (done.2.1.trans (table.cursor.trans cur.symm))
    rw [Call.miss_probes price,price]; exact native
  exact ⟨_,actual,zero,actual.rax.trans no,zero ▸ table_return t.toTable actual ⟨i,hi,cur⟩⟩

/-- The AND on R13W uses the shift count still in RBP after service. -/
def advance (x : XSt) := x.set 13 (unmark (x.r 13) (x.r 5))

theorem advance_frame (x : XSt) : Frame x (advance x) :=
  ⟨by simp [advance,RSP], fun _ _ _ => rfl⟩

theorem advance_active (t : Table x p (unmark m j)) (r : x.r 13 = m) (q : x.r 5 = j) :
    Active (advance x) p (unmark m j) :=
  ⟨t.transport (fun _ _ => rfl),by simp [advance,r,q]⟩

#print axioms pick
#print axioms miss
end FormLang.Architecture.ServiceResidentWitnessElf.Scheduler
