import FormLang.Machine.Spine
import FormLang.Machine.TrapFrame

namespace FormLang.Machine.SpineIdle
open Proc Spine GateOrigins

variable {i : Inputs} {f : File} {k : Kernel.Image} {sz : Sizes} {top : Nat}

theorem keep {g : Frame} (h : Kernel.Admitted i f k) (sm : Ceiling top)
    (inc : Incoming k sz top g k.raw.idle) (room : TimerWake.normal g.sp)
    (r : TrapStart.GPR) (flags : TrapReturn.W) :
    let m := TimerWake.memory g.mem g.sp r (BitVec.ofNat 64 (k.raw.idle + 2)) (flags ||| 512)
    Same g.sp.toNat top g.mem m ∧ Incoming k sz top {g with mem := m} k.raw.idle ∧
      (PhysicalFetch.intact f g.mem → PhysicalFetch.intact f m) := by
  intro m
  have bound := sm.small
  have same : Same g.sp.toNat top g.mem m := by
    intro a lo hi
    unfold TimerWake.normal at room
    apply TrapFrame.timerFootprint
    · intro j hj e
      have eq := congrArg UInt64.toNat e
      simp only [TimerWake.base, UInt64.toNat_add, UInt64.toNat_ofNat'] at eq
      omega
    · intro j hj e
      have eq := congrArg UInt64.toNat e
      have tick : TimerWake.tick.toNat = 0x16d020 := by decide
      simp only [UInt64.toNat_add, tick, UInt64.toNat_ofNat'] at eq
      omega
  obtain ⟨low, high, back⟩ := inc
  refine ⟨same, ⟨low, high, ?_⟩, fun init => TrapFrame.timer h.elf init room r _ _⟩
  change Back k sz top m g.bp (g.sp+8) (readLE m g.sp 8).toNat k.raw.idle
  rw [same.read sm (Nat.le_refl _) high]
  apply back.keep sm
  intro a ha
  simp only [UInt64.toNat_add, UInt64.toNat_ofNat] at ha
  exact same a (by omega)

end FormLang.Machine.SpineIdle
