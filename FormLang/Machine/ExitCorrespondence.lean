import FormLang.Machine.Supervisor

namespace FormLang.Machine.ExitCorrespondence
open Proc GateOrigins Spine Supervisor

variable {i : Inputs} {f : File} {k : Kernel.Image} {sz : Sizes} {top : Nat}
  {p : Native} {x : Out}

private theorem halted {m : RAM} {b : Ports.Bank} (init : PhysicalFetch.intact f m) :
    SameOutput f k sz top (fatal m b) (fatal m b) :=
  ⟨.outside (a := .halt) trivial init, rfl, rfl⟩

theorem release (m : RAM) (addr : Word) (s : TrapReturn.Saved) (b : Ports.Bank)
    (init : PhysicalFetch.intact f m) (after : PhysicalFetch.intact f (ReturnBytes.write m addr)) :
    SameOutput f k sz top (Supervisor.release b m addr) (Supervisor.restore b s m addr) := by
  unfold Supervisor.release Supervisor.restore
  rw [ReturnBytes.result, TrapReturn.validation]
  simp only
  split
  · rename_i good
    refine ⟨.outside (a := .user (TrapReturn.expected (PackedTrap.view m addr))) ?_ after, rfl, rfl⟩
    exact ⟨rfl, rfl, good.1, good.2, TrapReturn.safe_flags (PackedTrap.view m addr 152)⟩
  · exact halted init

theorem trap (h : Kernel.Admitted i f k) (link : Match f k sz top x p)
    (loc : At k sz top x .trapReturn) (s : TrapReturn.Saved) (e : Sample) (b : Ports.Bank) :
    SameOutput f k sz top (sourceAt k e b x .trapReturn) (targetAt f k s e b p .trapReturn) := by
  rw [sourceAt, targetAt, link.agree.2.1]
  split
  · apply release _ _ _ _ link.text
    rw [show x.frame.sp = 0x16cf50 from loc.frame]
    exact TrapFrame.restore h.elf link.text
  · exact halted link.text

theorem rejection (f : File) (k : Kernel.Image) (p : Native) (s : TrapReturn.Saved)
    (e : Sample) (b : Ports.Bank) :
    let v := PackedTrap.view p.2.f.mem p.2.f.sp
    targetAt f k s e b p .trapReturn = fatal p.2.f.mem b ↔
      v 144 ≠ 35 ∨ ¬ (v 136 < 0x800000000000 ∧ v 160 < 0x800000000000) := by
  intro v
  rw [targetAt, Supervisor.restore, ReturnBytes.result, TrapReturn.validation]
  simp only [← show v = PackedTrap.view p.2.f.mem p.2.f.sp from rfl]
  split
  · rename_i sel
    simp only [sel, ne_eq, not_true_eq_false, false_or]
    by_cases good : v 136 < 0x800000000000 ∧ v 160 < 0x800000000000
    · rw [ite_eq_left good]
      exact iff_of_false (by intro h; cases h) (fun bad => bad good)
    · rw [ite_eq_right good]
      exact iff_of_true rfl good
  · rename_i sel
    exact iff_of_true rfl (Or.inl sel)

end FormLang.Machine.ExitCorrespondence
