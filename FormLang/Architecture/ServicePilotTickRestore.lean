import FormLang.Architecture.ServicePilotPrefixTimer

/-! Conditional return from IRQ0 at a live Invoke boundary. Only the restore
slice executes here. Neither scheduling nor a resumed guest trace is asserted. -/
namespace FormLang.Architecture.ServicePilotTickRestore
open Backend.X64 Backend.X64ShippedAccept Backend.X64ShippedPaired
open Sys.X86Trap (St canonical)
open BootInterrupt (save regs install current)
open ServicePilotWitnessElf (pilot)
open ServicePilotPrefixTimer (Prefix Delivered entry view)
open ServicePilotRetirement (flags pilot_checks)

structure Restored (y : XSt) (pc : Nat) (post : XSt) (scratch v : St) : Prop where
  execute : BootRestore.execute pilot (BootRestore.view post false scratch) = some v
  gpr : ∀ r ∈ regs, v.gpr r = y.r r
  rip : v.rip = pc
  cs : v.cs = 0x23
  rflags : v.rflags = flags y
  rsp : 8 * v.rsp = y.r RSP
  ss : v.ss = 0x1b
  cpl : Sys.X86Trap.cpl v = 3

private theorem same (s : St) : BootRestore.execute pilot s = BootRestore.execute staged s := by
  unfold BootRestore.execute
  rw [ServicePilotOnly.restore pilot_checks.image, PairedImage.restore_site staged_paired]

variable {mem : BootByteWalk.Bytes} {u : St} {y post : XSt} {pc k : Nat}
  {gf : Nat → Nat} {irr : Nat → Bool}

/-- Given retention of the consumed words, arbitrary scratch registers suffice.
Only the reference image uses paired admission. -/
theorem restore {credit : Nat} (p : ServicePilotPrefixTimer.IRQReady mem u y pc credit) (d : Delivered y (view mem u y pc) gf irr)
    (r : BootRestore.Retained false (save (entry y (view mem u y pc) gf)) post)
    (scratch : St) : ∃ v, Restored y pc post scratch v := by
  let x := entry y (view mem u y pc) gf
  have fields : x.m.mem (x.r RSP + 16) = pc ∧ x.m.mem (x.r RSP + 32) = flags y ∧
      x.m.mem (x.r RSP + 40) = 8 * (view mem u y pc).rsp ∧
      x.m.mem (x.r RSP + 48) = (view mem u y pc).ss := by
    simp [x, entry, install, BootGate.trap, XSt.r, X86.upd, current, ServicePilotDenied.frame_val,
      show (view mem u y pc).rip = pc from rfl, show (view mem u y pc).rflags = flags y from rfl]
  obtain ⟨ip, fl, sp, seg⟩ := fields
  have low : canonical pc := Or.inl (Nat.lt_trans p.code.2 (by decide))
  obtain ⟨v, path, g, i, c, f, t, s, priv⟩ := BootRestore.delayed staged_paired d.saved r scratch
    (ip.symm ▸ low) d.incoming.cs (by rw [sp]; simp)
  refine ⟨v, (same _).trans path, ?_, i.trans ip, c, f.trans fl, t.trans (sp.trans p.aligned),
    s.trans (seg.trans p.ss), priv⟩
  intro j hj
  have ne : j ≠ RSP := (by decide : ∀ a ∈ regs, a ≠ RSP) j hj
  exact (g j hj).trans (ite_eq_right ne)

theorem run {credit : Nat} (p : Prefix mem u y pc k credit) (d : Delivered y (view mem u y pc) gf irr)
    (r : BootRestore.Retained false (save (entry y (view mem u y pc) gf)) post)
    (scratch : St) : ∃ v, Restored y pc post scratch v :=
  restore p.irq d r scratch

#print axioms restore
#print axioms run
end FormLang.Architecture.ServicePilotTickRestore
