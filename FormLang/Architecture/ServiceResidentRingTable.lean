import FormLang.Architecture.ServiceResidentRingCode

/-! GP and outstanding-mask projections for the linked controller. GP starts
with arbitrary data. The zeroing pass, CUR write, sixteen links and the
conditional shadow stores below are *ordered word updates*, not execution
of the compiler's loop instructions. No ring is reinstalled between rounds.
The independent 16-bit register mask is updated using the low half of the
complemented shift operand. Its flags agree even above the last owner. -/
namespace FormLang.Architecture.ServiceResidentWitnessElf.Scheduler
open Backend.X64 Sys.KReady Sys.KReady.Progress Sys.Kernel
open Sys.KReady.X64 (view addr)

variable {x y : XSt} {m p i j a : Nat}

def GP (a : Nat) := 0x600000 ≤ a ∧ a < 0x601000

structure Table (x : XSt) (p m : Nat) : Prop where
  index : ∃ i, i < 16 ∧ p = rec i
  small : m < 2^16
  cursor : (view x).mem CUR = p
  links : Ring 16 (view x).mem
  flags : ∀ j, j < 16 → flag (view x).mem 64 j = maskFlag m j

theorem flag_bound (m j : Nat) : maskFlag m j ≤ 1 := Nat.and_le_right

theorem flag_eq (m j : Nat) : maskFlag m j = if m.testBit j then 1 else 0 := by
  have := flag_bound m j
  split
  · next h => have := maskFlag_ne.mpr h; omega
  · next h => exact Classical.byContradiction (fun ne => h (maskFlag_ne.mp ne))

def unmark (m i : Nat) := m &&& ((2^16-1) ^^^ 2^i)

theorem unmark_bound (hm : m < 2^16) (i : Nat) : unmark m i < 2^16 :=
  Nat.lt_of_le_of_lt Nat.and_le_left hm

theorem unmark_flags (hm : m < 2^16) (i : Nat) :
    maskFlag (unmark m i) = Isa.upd (maskFlag m) i 0 := by
  funext j
  by_cases hj : j < 16
  · have on : (65535 : Nat).testBit j = true := by
      rw [show (65535 : Nat) = 2^16-1 by decide, Nat.testBit_two_pow_sub_one]
      exact decide_eq_true hj
    by_cases hi : j = i
    · subst j; simp [Isa.upd,flag_eq,unmark,on]
    · simp [Isa.upd,hi,flag_eq,unmark,on,Ne.symm hi]
  · have high := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hm
      (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hj)))
    simp [Isa.upd,flag_eq,unmark,high]

theorem Table.transport (t : Table x p m) (frame : ∀ a, GP a → y.m.mem a = x.m.mem a) :
    Table y p m := by
  have same (k : Nat) (hk : k < 512) : (view y).mem k = (view x).mem k :=
    frame _ (by unfold GP addr Sys.KReady.X64.base; omega)
  refine ⟨t.index,t.small,(same _ (by decide)).trans t.cursor,?_,?_⟩
  · intro j hj; rw [same _ (by unfold Sys.Kernel.rec TT; omega),t.links j hj]
  · intro j hj; exact (same _ (by unfold Sys.Kernel.rec TT; omega)).trans (t.flags j hj)

/-- A sequence of increasing-index, optional writes to qword slots. -/
private def sweep (x : XSt) (slot : Nat → Nat) (value : Nat → Option Nat) : Nat → XSt
  | 0 => x
  | k+1 =>
    let u := sweep x slot value k
    match value k with
    | none => u
    | some v => u.setM (addr (slot k)) v

private theorem sweep_read (x : XSt) (slot : Nat → Nat) (value : Nat → Option Nat)
    (inj : ∀ i j, slot i = slot j → i = j) (n j : Nat) :
    (view (sweep x slot value n)).mem (slot j) =
      if j < n then (value j).getD ((view x).mem (slot j)) else (view x).mem (slot j) := by
  induction n with
  | zero => simp [sweep]
  | succ n ih =>
    have eq : addr (slot j) = addr (slot n) ↔ j = n :=
      ⟨fun h => inj j n (by unfold addr at h; omega),congrArg (fun k => addr (slot k))⟩
    rw [sweep]
    by_cases h : j = n
    · subst j; cases e : value n <;> simp [view,XSt.setM,X86.upd] at ih ⊢; exact ih
    · have lt : j < n+1 ↔ j < n := by omega
      cases value n <;> simp only [view,XSt.setM,X86.upd,eq,ite_eq_right h,lt] at ih ⊢ <;> exact ih

private theorem sweep_other (x : XSt) (slot : Nat → Nat) (value : Nat → Option Nat)
    (n : Nat) (away : ∀ j, j < n → a ≠ addr (slot j)) :
    (sweep x slot value n).m.mem a = x.m.mem a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have prev := ih (fun j hj => away j (by omega))
    rw [sweep]; cases value n
    · exact prev
    · exact (ite_eq_right (away n (by omega))).trans prev

private theorem sweep_regs (x : XSt) (slot : Nat → Nat) (value : Nat → Option Nat) (n : Nat) :
    (sweep x slot value n).r = x.r := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sweep]; cases value n <;> exact ih

private def linkSlot (i : Nat) := rec i + 3
private def flagSlot (i : Nat) := rec i + 64
private def selected (m i : Nat) : Option Nat :=
  if maskFlag m i = 0 then none else some 1

/-- Expose just the two induction interfaces for the live startup proof. -/
def clearMem (x : XSt) (n : Nat) := sweep x id (fun _ => some 0) n

def linkMem (x : XSt) (n : Nat) :=
  sweep x linkSlot (fun i => some (rec ((i+1)%16))) n

theorem clearMem_zero (x : XSt) : clearMem x 0 = x := rfl
theorem linkMem_zero (x : XSt) : linkMem x 0 = x := rfl

theorem clearMem_step (x : XSt) (k : Nat) :
    clearMem x (k+1) = (clearMem x k).setM (addr k) 0 := rfl

theorem linkMem_step (x : XSt) (k : Nat) :
    linkMem x (k+1) = (linkMem x k).setM (addr (rec k + 3)) (rec ((k+1)%16)) := rfl

def install (x : XSt) :=
  sweep ((sweep x id (fun _ => some 0) 512).setM (addr CUR) (rec 15))
    linkSlot (fun i => some (rec ((i+1)%16))) 16

private theorem sweep_form (x : XSt) (slot : Nat → Nat) (value : Nat → Option Nat)
    (n : Nat) : ∃ mem, sweep x slot value n = {x with m := {x.m with mem := mem}} := by
  induction n with
  | zero => exact ⟨_, rfl⟩
  | succ n ih =>
    obtain ⟨mem, e⟩ := ih
    rw [sweep, e]
    cases value n <;> exact ⟨_, rfl⟩

/-- A caller with the actual memory result need not replay either table pass. -/
theorem install_form (x : XSt) (mem : Nat → Nat) (eq : (install x).m.mem = mem) :
    install x = {x with m := {x.m with mem := mem}} := by
  obtain ⟨m, z⟩ := sweep_form x id (fun _ => some 0) 512
  obtain ⟨l, r⟩ := sweep_form (({x with m := {x.m with mem := m}} : XSt).setM (addr CUR) (rec 15))
    linkSlot (fun i => some (rec ((i+1)%16))) 16
  unfold install at eq ⊢
  rw [z, r] at eq ⊢
  change l = mem at eq
  subst mem
  rfl

#print axioms install_form

def mark (x : XSt) (m : Nat) := sweep x flagSlot (selected m) 16

private theorem away_links {a : Nat} (h : a = CUR ∨ 128 ≤ a) :
    ∀ j, j < 16 → addr a ≠ addr (linkSlot j) := by
  intro j hj; unfold addr linkSlot Sys.Kernel.rec TT; unfold CUR at h; omega

theorem installed (x : XSt) : Table (install x) (rec 15) 0 := by
  refine ⟨⟨15,by decide,rfl⟩,by decide,?_,?_,?_⟩
  · unfold install view
    dsimp only
    rw [sweep_other _ _ _ _ (away_links (.inl rfl))]
    simp only [XSt.setM,X86.upd,ite_true]
  · intro j hj
    unfold install
    rw [show rec j + 3 = linkSlot j from rfl, sweep_read _ _ _
      (by intros i k h; unfold linkSlot Sys.Kernel.rec at h; omega),ite_eq_left hj]
    rfl
  · intro j hj
    have lo : 128 ≤ flagSlot j := by unfold flagSlot Sys.Kernel.rec TT; omega
    have away : addr (flagSlot j) ≠ addr CUR := by unfold addr CUR; omega
    unfold flag view install
    dsimp only
    rw [show rec j + 64 = flagSlot j from rfl, sweep_other _ _ _ _ (away_links (.inr lo))]
    simp only [XSt.setM,X86.upd,ite_eq_right away]
    have z := sweep_read x id (fun _ => some 0) (fun _ _ h => h) 512 (flagSlot j)
    rw [ite_eq_left (by unfold flagSlot Sys.Kernel.rec TT; omega)] at z
    simp only [view,id_eq,Option.getD] at z
    rw [z]; simp [maskFlag]

theorem marked (t : Table x p 0) (sm : m < 2^16) : Table (mark x m) p m := by
  have keep (a : Nat) (ha : a < 128) : (view (mark x m)).mem a = (view x).mem a :=
    sweep_other _ _ _ _ (by intro j _; unfold addr flagSlot Sys.Kernel.rec TT; omega)
  refine ⟨t.index,sm,(keep _ (by decide)).trans t.cursor,?_,?_⟩
  · intro j hj; rw [keep _ (by unfold Sys.Kernel.rec TT; omega), t.links j hj]
  · intro j hj
    change (view (mark x m)).mem (flagSlot j) = _
    have old : (view x).mem (flagSlot j) = 0 := (t.flags j hj).trans (by simp [maskFlag])
    have small := flag_bound m j
    unfold mark
    rw [sweep_read _ _ _ (by intros i k h; unfold flagSlot Sys.Kernel.rec at h; omega),
      ite_eq_left hj,old,selected]
    split <;> simp only [Option.getD] <;> omega

theorem install_regs (x : XSt) : (install x).r = x.r := by
  have same (u : XSt) : (u.setM (addr CUR) (rec 15)).r = u.r := rfl
  unfold install; rw [sweep_regs,same,sweep_regs]
theorem mark_regs (x : XSt) (m : Nat) : (mark x m).r = x.r := sweep_regs ..

theorem install_frame (x : XSt) (a : Nat) (away : ¬GP a) :
    (install x).m.mem a = x.m.mem a := by
  have out (i : Nat) (hi : i < 512) : a ≠ addr i := by
    unfold GP at away; unfold addr Sys.KReady.X64.base; omega
  unfold install
  rw [sweep_other _ _ _ _ (by intro j hj; apply out; unfold linkSlot Sys.Kernel.rec TT; omega)]
  simp only [XSt.setM,X86.upd,ite_eq_right (out CUR (by decide))]
  exact sweep_other _ _ _ _ out

theorem mark_frame (x : XSt) (m a : Nat) (away : ¬GP a) :
    (mark x m).m.mem a = x.m.mem a := by
  unfold GP at away
  exact sweep_other _ _ _ _ (by
    intro j hj; unfold addr Sys.KReady.X64.base flagSlot Sys.Kernel.rec TT; omega)

end FormLang.Architecture.ServiceResidentWitnessElf.Scheduler
