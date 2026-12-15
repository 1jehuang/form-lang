import FormLang.Architecture.ServicePlatformSwitchWindow
import FormLang.Architecture.ServicePlatformFirstResume

namespace FormLang.Architecture.ServicePlatformSwitchStart
open Backend.X64 BootByteWalk
open Sys.KBootPages (Tenant)
open Sys.X86Trap (St)
open ServicePlatformFirstSplit ServicePlatformFirstData ServicePlatformFirstResume
open ServicePlatformStepRead

/-- Fetches and execution alternate on the live memory across the root switch. -/
inductive Trace (t : Tenant) (w : XSt) (m : Bytes) (scratch : St) : Output → Prop where
  | mk {m₁ selected p m₂ x published m₃ y saved n u}
      (gate : gather t 0x10011b m 10 = some (PairedImage.firstJob.data.toList, m₁))
      (select : ServicePlatformSwitchStep.window 0x10011b 0x100337 2 PairedImage.firstJob w m₁ =
        some (selected, p))
      (pre : gather t 0x100337 p 15 = some (before.data.toList, m₂))
      (switch : ServicePlatformSwitchStep.window 0x100337 0x100346 3 before selected m₂ =
        some (x, published))
      (root : x.m.cr3 = Sys.KBootPages.root .a * 4096)
      (post : gather .a 0x100346 published 22 = some (after.data.toList, m₃))
      (arm : ServicePlatformSwitchStep.window 0x100346 0x10035c 3 after x m₃ = some (y, saved))
      (frame : y.r RSP = BootInterrupt.frame false)
      (code : gather .a 0x10035c saved 39 = some (PairedImage.restoreBytes.data.toList, n))
      (restore : ServicePlatformSwitchReturn.restore PairedImage.restoreBytes (replace y n) false scratch =
        some u)
      (gdt : check n u = true) :
      Trace t w m scratch ⟨replace y n, n, BootTSS.fromBytes n 0x1010c0 u⟩

private theorem checked {b : Bool} {a} (h : guard b = some a) : b = true := by
  cases b <;> simp [guard, failure] at *

private theorem rooted {x m z n} (h : underA x m = some (z,n)) :
    x.m.cr3 = Sys.KBootPages.root .a * 4096 ∧ x = z ∧ m = n := by
  unfold underA at h
  split at h
  · rename_i eq
    exact ⟨eq_of_beq eq, Prod.mk.inj (Option.some.inj h)⟩
  · cases h

theorem trace {t w m scratch o} (ok : ServicePlatformFirstResume.run t w m scratch = some o) :
    Trace t w m scratch o := by
  simp only [run, beginJob, arm, restore, bind, Option.bind_eq_some_iff, Prod.exists] at ok
  obtain ⟨_, _, ⟨_, _, g, _, _, select, _, _, pre, x, published, switch, root⟩,
    _, _, ⟨_, _, post, y, saved, armStep, _, frame, ready⟩, _, n, code, u, ret, _, gdt, out⟩ := ok
  obtain ⟨hroot, rfl, rfl⟩ := rooted root
  simp only [pure, Option.some.injEq, Prod.mk.injEq] at ready out
  obtain ⟨rfl, rfl⟩ := ready
  subst o
  obtain ⟨rfl, gate⟩ := ServicePlatformSwitchWindow.pull g
  obtain ⟨rfl, fetchedPre⟩ := ServicePlatformSwitchWindow.pull pre
  obtain ⟨rfl, fetchedPost⟩ := ServicePlatformSwitchWindow.pull post
  obtain ⟨rfl, fetchedCode⟩ := ServicePlatformSwitchWindow.pull code
  exact .mk gate select fetchedPre switch hroot fetchedPost armStep
    (eq_of_beq (checked frame)) fetchedCode ret (checked gdt)

end FormLang.Architecture.ServicePlatformSwitchStart
