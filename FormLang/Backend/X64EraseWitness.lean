import FormLang.Backend.X64RetirePair

/-! A simultaneous memory witness for either reset order. Install just the
three live page-table words per job. The switch replaces the cached translations
and registers, but does not reload memory. This constructs warm entry states,
not a boot, TLB refill or supervisor execution trace. -/
namespace FormLang.Backend.X64.Scrub.Low
open Isa Sys KBootPages Architecture

private def install (t : Tenant) (m : Nat → Nat) :=
  X86.upd (X86.upd (X86.upd m (root t*4096) ((root t+1)*4096+39))
    ((root t+1)*4096) ((root t+2)*4096+39)) ((root t+2)*4096) 227

def resetMemory (dirty : Nat → Nat) := install .a (install .b dirty)

/-- Normalizing the six accessed/dirty table words does not change any
physical location at or above the second job's private pages. -/
theorem resetMemory_high (dirty : Nat → Nat) {a : Nat} (hi : Placement.dataPA .b ≤ a) :
    resetMemory dirty a = dirty a := by
  have keep (t : Tenant) (m : Nat → Nat) : install t m a = m a := by
    have : (root t+2)*4096 < Placement.dataPA .b := by cases t <;> decide
    unfold install X86.upd
    rw [ite_eq_right,ite_eq_right,ite_eq_right]
    all_goals omega
  rw [resetMemory,keep,keep]

theorem resetMemory_private (dirty : Nat → Nat) (t : Tenant) (a : Nat)
    (h : privateByte t a) : resetMemory dirty (cell a) = dirty (cell a) := by
  have keep (j : Tenant) (m : Nat → Nat) : install j m (cell a) = m (cell a) := by
    have sep : cell a < root j*4096 ∨ (root j+2)*4096 < cell a := by
      cases t <;> cases j <;> simp [privateByte,root,cell] at h ⊢ <;> omega
    unfold install X86.upd
    rw [ite_eq_right,ite_eq_right,ite_eq_right]
    all_goals omega
  rw [resetMemory,keep,keep]

private def cache (t : Tenant) (q v : Nat) :=
  if q = 0 ∧ v < 512 then some (X86.enc (leaf t (v*4096)) true) else none

private theorem lookup (t : Tenant) (a : Nat) (low : X86.vpn a < 512) :
    X86.look (cache t) 0 (X86.vpn a) = some (X86.enc (leaf t a) true) := by
  have eq : leaf t (X86.vpn a * 4096) = leaf t a := by simp [leaf,X86.vpn]
  simp only [X86.look,cache,low,true_and,eq_self,ite_true,eq]

/-- A hot CPL0 caller. The low identity map is cached under PCID zero. -/
def resetCaller (b : ByteArray) (t : Tenant) (m : Nat → Nat) : XSt :=
  { m := {
      mem := m
      reg := fun i => if i = 7 then entry b (root t+6) 3 / 8
        else if i = 6 then 1024 else if i = RSP then stack t else 0
      cr3 := root t * 4096
      tlb := cache t
      btb := fun _ => none
      specCtrl := 0 } }

private theorem caller_prepared {b t m} (ok : PairedImage.accept b)
    (layout : Placement.layout b t) (path : Tables t (resetCaller b t m)) :
    Prepared b t (resetCaller b t m) := by
  refine ⟨layout,(linked ok t (resetCaller b t m)).2.mpr path,rfl,?_,rfl,rfl,rfl⟩
  intro a ha
  have low : a / 4096 < 512 := by
    cases t <;> simp [used,privateByte,stack,root] at ha <;> omega
  have hit : X86.pcid (resetCaller b t m).m = 0 := Nat.mul_mod_left _ _
  simp only [hit]
  exact lookup t a low

theorem reset_prepared {b t} (ok : PairedImage.accept b) (layout : Placement.layout b t)
    (dirty : Nat → Nat) : Prepared b t (resetCaller b t (resetMemory dirty)) := by
  apply caller_prepared ok layout
  cases t <;> exact ⟨rfl,rfl,rfl,rfl⟩

/-- Both calls run to the RET instruction. Each costs 11283 steps, excluding
RET itself and the switch. The second caller inherits all of the first result's
memory, including the first tenant's just-cleared bytes. -/
theorem erase_witness {b t} (ok : PairedImage.accept b)
    (layout : Placement.layout b t) (other : Placement.layout b (peer t))
    (dirty : Nat → Nat) :
    let x := resetCaller b t (resetMemory dirty)
    ∃ y w n m,
      let v := resetCaller b (peer t) y.m.mem
      Prepared b t x ∧ XSteps reset 0 x 28 y n ∧
      Prepared b (peer t) v ∧ XSteps reset 0 v 28 w m ∧
      n = 11283 ∧ m = 11283 ∧ n + m = 22566 ∧
      (∀ i, privateByte t i → byte y i = 0 ∧ byte w i = byte y i) ∧
      (∀ i, privateByte (peer t) i → byte y i = getB (dirty (cell i)) (i%8) 1) ∧
      ∀ j i, privateByte j i → byte w i = 0 := by
  intro x
  have p := reset_prepared ok layout dirty
  obtain ⟨_,_,y,r,res,_,zero,_⟩ := paired ok layout p.path p.cpl p.warm p.ptr p.len p.sp
  let v := resetCaller b (peer t) y.m.mem
  have q : Prepared b (peer t) v := by
    apply caller_prepared ok other
    have frame := tables_preserved res (peer t)
    refine ⟨rfl,?_,?_,?_⟩
    all_goals
      simp only [resetCaller]
      rw [frame _ (by omega) (by omega)]
      cases t <;> rfl
  obtain ⟨_,_,w,s,_⟩ := paired ok other q.path q.cpl q.warm q.ptr q.len q.sp
  obtain ⟨cost,untouched,cleared⟩ := both_cleared (v := v) ok p r (fun _ _ => rfl) q s
  refine ⟨y,w,11283,11283,p,r,q,s,rfl,rfl,cost,?_,?_,cleared⟩
  · intro i hi
    exact ⟨zero i hi,(cleared t i hi).trans (zero i hi).symm⟩
  · intro i hi
    rw [untouched i hi]
    unfold byte
    rw [show (resetCaller b t (resetMemory dirty)).m.mem = resetMemory dirty from rfl,
      resetMemory_private dirty _ i hi]

end FormLang.Backend.X64.Scrub.Low
