import FormLang.Machine.PackedTrap
import FormLang.Machine.ProcRAM

namespace FormLang.Machine.ReturnBytes
open Proc TrapReturn PackedTrap

def write (m : Proc.RAM) (b : Proc.Word) : Proc.RAM :=
  let a := writeLE m (b + 144) 35 8
  let d := writeLE a (b + 168) 27 8
  writeLE d (b + 152) (UInt64.ofBitVec (clean (view d b 152))) 8

theorem frame (m : RAM) (b x : Word)
    (h : ∀ i < 8, b + 144 + UInt64.ofNat i ≠ x ∧ b + 168 + UInt64.ofNat i ≠ x ∧
      b + 152 + UInt64.ofNat i ≠ x) : write m b x = m x := by
  unfold write
  rw [write_away _ _ _ _ _ (fun i hi => (h i hi).2.2),
      write_away _ _ _ _ _ (fun i hi => (h i hi).2.1),
      write_away _ _ _ _ _ (fun i hi => (h i hi).1)]

private theorem store (m : RAM) (b v : Word) (k j : Nat) (hk : k < 22) (hj : j < 22) :
    view (writeLE m (b + UInt64.ofNat (8*k)) v 8) b (8*j) =
      if 8*j = 8*k then v.toBitVec else view m b (8*j) := by
  unfold view
  split
  · have : j = k := by omega
    subst j
    rw [read_write_q]
  · have a := StackBytes.read_write_cell m (b + UInt64.ofNat (8*22)) v
      (n := 22) (i := k) (j := j) (by decide) (by omega) (by omega) (by omega)
    unfold StackBytes.cell at a
    rw [UInt64.add_sub_cancel] at a
    rw [a]

theorem reads (m : RAM) (b : Word) (i : Nat) (hi : i < 22) :
    view (write m b) b (8*i) = force (view m b) (8*i) := by
  let a := writeLE m (b + 144) 35 8
  let d := writeLE a (b + 168) 27 8
  have mid (j : Nat) (hj : j < 22) : view d b (8*j) =
      if 8*j = 168 then 27 else if 8*j = 144 then 35 else view m b (8*j) := by
    exact (store a b 27 21 j (by decide) hj).trans
      (congrArg (fun x : W => if 8*j = 168 then 27 else x) (store m b 35 18 j (by decide) hj))
  refine (store d b (UInt64.ofBitVec (clean (view d b 152))) 19 i (by decide) hi).trans ?_
  have fl : view d b 152 = view m b 152 := mid 19 (by decide)
  rw [fl, mid i hi]
  simp only [force, show 8*19 = 152 by decide]
  split <;> rename_i h <;> simp [h] <;> split <;> simp_all

private theorem regs (f : TrapReturn.Frame) (c : Bool) :
    (restore f c).regs = fun r => f (8*r.ctorIdx) := by
  funext r
  cases r <;> rfl

theorem physical (m : RAM) (b : Word) (c : Bool) :
    let g := view (write m b) b
    iret g (restore g c) = expected (view m b) ∧
    sysret g (restore g c) = sysret (force (view m b)) (restore (force (view m b)) c) := by
  intro g
  let f := force (view m b)
  have r : (restore g c).regs = (restore f c).regs := by
    rw [regs, regs]
    funext q
    exact reads m b q.ctorIdx (by cases q <;> decide)
  constructor
  · apply Eq.trans _ (forced (view m b) c)
    change User.mk (restore g c).regs (g 136) (g 144) (g 152) (g 160) (g 168) =
      User.mk (restore f c).regs (f 136) (f 144) (f 152) (f 160) (f 168)
    rw [r,show g 136 = f 136 from reads m b 17 (by decide),
      show g 144 = f 144 from reads m b 18 (by decide),
      show g 152 = f 152 from reads m b 19 (by decide),
      show g 160 = f 160 from reads m b 20 (by decide),
      show g 168 = f 168 from reads m b 21 (by decide)]
  · unfold sysret
    rw [r, show (restore g c).off + 40 = 160 by rfl,
      show g 160 = f 160 from reads m b 20 (by decide)]
    rfl

def run (s : Saved) (m : RAM) (b : Word) : RAM × Option User :=
  let f := view m b
  if ((f 136 ||| f 160) >>> 47) != 0 then (m,none) else
  let g := view (write m b) b
  let p := restore g (carry s f)
  (write m b, some (if p.cf then sysret g p else iret g p))

theorem result (s : Saved) (m : RAM) (b : Word) :
    run s m b = match validate s (view m b) with
      | none => (m,none)
      | some u => (write m b,some u) := by
  unfold run validate
  simp only
  split
  · rfl
  · simp only [show ∀ (g : TrapReturn.Frame) (c : Bool), (restore g c).cf = c from fun _ _ => rfl]
    split
    · rw [(physical m b _).2]
    · rw [(physical m b _).1, forced]

end FormLang.Machine.ReturnBytes
