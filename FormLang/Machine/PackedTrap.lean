import FormLang.Machine.StackBytes
import FormLang.Machine.TrapStart
import FormLang.Machine.BootLong

namespace FormLang.Machine.PackedTrap
open Proc TrapReturn

def writeFrame (m : RAM) (base : Word) : TrapStart.Words → RAM
  | [] => m
  | x :: xs => writeLE (writeFrame m (base + 8) xs) base (UInt64.ofBitVec x) 8

def view (m : RAM) (base : Word) : TrapReturn.Frame := fun off =>
  (readLE m (base + UInt64.ofNat off) 8).toBitVec

private theorem ahead (m : RAM) (b v : Word) (i : Nat) (hi : i < 22) :
    readLE (writeLE m b v 8) (b + 8 + UInt64.ofNat (8*i)) 8 =
    readLE m (b + 8 + UInt64.ofNat (8*i)) 8 := by
  have h := StackBytes.read_write_cell m (b + UInt64.ofNat (8*22)) v
    (n := 22) (i := 0) (j := i+1) (by decide) (by decide) hi (by omega)
  unfold StackBytes.cell at h
  rw [UInt64.add_sub_cancel, show UInt64.ofNat (8*0) = 0 by rfl, UInt64.add_zero,
    Nat.mul_succ 8 i, Nat.add_comm (8*i), UInt64.ofNat_add, ← UInt64.add_assoc] at h
  exact h

theorem serialized (m : RAM) (b : Word) (xs : TrapStart.Words)
    (hn : xs.length ≤ 22) (i : Nat) (hi : i < xs.length) :
    view (writeFrame m b xs) b (8*i) = TrapStart.view xs (8*i) := by
  simp only [TrapStart.view, Nat.mul_div_cancel_left _ (by decide : 0 < 8), view]
  induction xs generalizing b i with
  | nil => simp at hi
  | cons x xs ih =>
    simp only [List.length_cons] at hn hi
    cases i with
    | zero => simp [writeFrame, read_write_q]
    | succ i =>
      rw [writeFrame, Nat.mul_succ, Nat.add_comm (8*i), UInt64.ofNat_add,
        ← UInt64.add_assoc, show UInt64.ofNat 8 = 8 by rfl, ahead _ _ _ i (by omega)]
      exact ih (b+8) (by omega) i (by omega)

def prepare (c : CPU) (b : Word) (xs : TrapStart.Words) : CPU :=
  { c with f := { c.f with sp := b, mem := writeFrame c.f.mem b xs } }

theorem handoff {f : Array UInt8} {s t : Nat} (h : BootLong.accept f s t = true)
    (c : CPU) (b : Word) (xs : TrapStart.Words) (hn : xs.length = 22) :
    ∃ p : CPU, BootLong.trap f (prepare c b xs) = some (↑t,p) ∧
      p.r .di = b ∧ p.f.sp = b - 8 ∧ readLE p.f.mem p.f.sp 8 = 0x1004bd ∧
      ∀ i < 22, view p.f.mem (p.r .di) (8*i) = TrapStart.view xs (8*i) := by
  refine ⟨_, (BootLong.handoff h 0 (prepare c b xs)).2, rfl, rfl, read_write_q _ _ _, ?_⟩
  intro i hi
  have a := ahead (writeFrame c.f.mem b xs) (b-8) 0x1004bd i hi
  rw [UInt64.sub_add_cancel] at a
  exact (congrArg UInt64.toBitVec a).trans (serialized c.f.mem b xs (by omega) i (by omega))

theorem saveRestore {f : Array UInt8} {s t : Nat} (h : BootLong.accept f s t = true)
    (c : CPU) (top : Word) (r : TrapStart.GPR) (v err ip cs flags sp ss : W) :
    let xs := TrapStart.trap r (TrapStart.tailWords v err ip cs flags sp ss)
    ∃ p : CPU, BootLong.trap f (prepare c (TrapStart.rsp top xs) xs) = some (↑t,p) ∧
      p.r .di = top - 176 ∧ p.f.sp = p.r .di - 8 ∧
      ∀ q, (restore (force (view p.f.mem (p.r .di))) false).regs q = r q := by
  intro xs
  have l := TrapStart.layout r v err ip cs flags sp ss top
  obtain ⟨p,a,b,d,_,e⟩ := handoff h c (TrapStart.rsp top xs) xs l.2.1
  refine ⟨p,a,b.trans l.2.2.1,by rw [b,d],?_⟩
  intro q
  rw [(popped _ false).2.2.1 q, e q.ctorIdx (by cases q <;> decide),
    ← (popped (TrapStart.view xs) false).2.2.1 q]
  exact l.2.2.2.1 q

theorem syscall {f : Array UInt8} {s t : Nat} (h : BootLong.accept f s t = true)
    (c : CPU) (sp flags : W) (r : TrapStart.GPR) :
    let xs := TrapStart.bootSys sp flags r
    ∃ p : CPU, BootLong.trap f (prepare c (TrapStart.rsp 0x16d000 xs) xs) = some (↑t,p) ∧
      p.r .di = 0x16cf50 ∧ p.f.sp = 0x16cf48 ∧
      view p.f.mem (p.r .di) 160 = sp ∧ view p.f.mem (p.r .di) 152 = flags ∧
      view p.f.mem (p.r .di) 136 = r .rcx := by
  intro xs
  obtain ⟨p,a,b,d,_,e⟩ := handoff h c (TrapStart.rsp 0x16d000 xs) xs rfl
  have addr := (TrapStart.syscall sp flags r).2.1
  refine ⟨p,a,b.trans addr,d.trans ?_,e 20 (by decide),e 19 (by decide),e 17 (by decide)⟩
  exact (congrArg (fun x : Word => x - 8) addr).trans (by decide)

end FormLang.Machine.PackedTrap
