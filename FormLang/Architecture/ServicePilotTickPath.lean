import FormLang.Architecture.ServicePilotTickRestore

/-! The decoded resume path reads the retained timer frame and live job record. -/
namespace FormLang.Architecture.ServicePilotTickPath
open Backend.X64 X86 BootPair Sys.KBootPages
open BootInterrupt (save frame)
open ServicePilotWitnessElf (pilot)
open ServicePilotPrefixTimer (Prefix Delivered entry view)
open ServicePilotRetirement (flags pilot_checks)
open ServicePilotTenantB (pathT pathT_a)

structure Loaded (y : XSt) (pc : Nat) (post : XSt) (t : MSt) : Prop where
  path : pathT pilot (post.r 0) post.m.mem post.m = some (t, ⟨pc, 0x23, flags y, y.r RSP, 0x1b⟩)
  cr3 : t.cr3 = jobCR3 pilot .a
  cpl : t.cpl = 3
  memory : t.mem = post.m.mem
  entered : t = ServicePilotReadyDerive.entered (ServicePilotIretLink.loaded pilot post.m) 1

private theorem root_eq {b : ByteArray} (ok : ServicePilotOnly.check b = true) (m : MSt) :
    (ServicePilotReadyDerive.entered (ServicePilotIretLink.loaded b m) 1).cr3 = jobCR3 b .a := by
  change jobCR3 b .a % 2^63 = _
  exact Nat.mod_eq_of_lt (ServicePilotIretLink.jobCR3_small (ServicePilotOnly.pages ok) .a)

variable {mem : BootByteWalk.Bytes} {u : Sys.X86Trap.St} {y post : XSt} {pc k : Nat}
  {gf : Nat → Nat} {irr : Nat → Bool}

theorem load {credit : Nat} (p : ServicePilotPrefixTimer.IRQReady mem u y pc credit) (d : Delivered y (view mem u y pc) gf irr)
    (r : BootRestore.Retained false (save (entry y (view mem u y pc) gf)) post)
    (sel : post.r 0 = token false) (record : post.m.mem (token false + 8) = jobCR3 pilot .a) :
    ∃ t, Loaded y pc post t := by
  have saved := d.frame_ready p
  generalize save (entry y (view mem u y pc) gf) = z at saved r
  let w := fun i => z.m.mem (0x10cf50 + 8*i)
  obtain ⟨-, -, ip, cs, fl, sp, ss, -⟩ := saved
  have words : w 17 = pc ∧ w 18 = 0x23 ∧ w 19 = flags y ∧ w 20 = y.r RSP ∧ w 21 = 0x1b :=
    ⟨ip, cs, fl, sp, ss⟩
  obtain ⟨ip, cs, fl, sp, ss⟩ := words
  have run := ServicePilotOnly.path_raw pilot_checks.image post.m.mem post.m w record
    (fun i lo hi => by
      have h := r i (.inr ⟨lo, hi⟩)
      rw [show frame false = 0x10cf50 by decide] at h
      exact h) (by rw [cs])
  rw [ip, cs, fl, sp, ss] at run
  refine ⟨ServicePilotReadyDerive.entered (ServicePilotIretLink.loaded pilot post.m) 1,
    ?_, ?_, rfl, rfl, rfl⟩
  · rw [sel, ← (ServicePilotOnly.sites pilot_checks.image).2.1, pathT_a]
    exact run
  · exact root_eq pilot_checks.image post.m

theorem path {credit : Nat} (p : Prefix mem u y pc k credit) (d : Delivered y (view mem u y pc) gf irr)
    (r : BootRestore.Retained false (save (entry y (view mem u y pc) gf)) post)
    (sel : post.r 0 = token false) (record : post.m.mem (token false + 8) = jobCR3 pilot .a) :
    ∃ t, Loaded y pc post t :=
  load p.irq d r sel record

#print axioms load
#print axioms path
end FormLang.Architecture.ServicePilotTickPath
