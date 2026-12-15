import FormLang.Architecture.ServicePlatformSwitchWindow
import FormLang.Architecture.ServicePlatformPeerResume

namespace FormLang.Architecture.ServicePlatformSwitchActual
open Backend.X64 BootByteWalk ServicePlatformFirstSplit
open ServicePlatformFirstResume (Output check)
open ServicePlatformFirstData (replace)
open ServicePlatformStepRead (gather)
open ServicePlatformSwitchStep (window)
open ServicePlatformPeerResume
open Sys.X86Trap (St)
open BootPair (token)
open ServiceHandoff (jobId)
open Sys.KBootPages (root)

/-- The live peer path threads the old job's published memory through both new-root fetches. -/
inductive Trace (i : Bool) (w : XSt) (scratch : St) : Output → Prop where
  | mk {a x published b y saved n u}
      (old : w.m.cr3 = root (jobId (!i)) * 4096)
      (selected : w.r 0 = token i)
      (first : gather (jobId (!i)) 0x100337 (ServicePlatformInitBytes.byte w) 15 =
        some (before.data.toList, a))
      (switch : window 0x100337 0x100346 3 before w a = some (x, published))
      (loaded : x.m.cr3 = root (jobId i) * 4096)
      (second : gather (jobId i) 0x100346 published 22 = some (after.data.toList, b))
      (arm : window 0x100346 0x10035c 3 after x b = some (y, saved))
      (frame : y.r RSP = BootInterrupt.frame i)
      (third : gather (jobId i) 0x10035c saved 39 = some (PairedImage.restoreBytes.data.toList, n))
      (restored : ServicePlatformSwitchReturn.restore PairedImage.restoreBytes (replace y n) i scratch =
        some u)
      (checked : check n u = true) :
      Trace i w scratch ⟨replace y n, n, BootTSS.fromBytes n 0x1010c0 u⟩

private theorem passed {p : Bool} {v} (h : (guard p : Option Unit) = some v) : p = true := by
  cases p <;> simp [guard, failure] at *

theorem trace {i w scratch o} (ok : ServicePlatformPeerResume.runAt i w scratch = some o) :
    Trace i w scratch o := by
  simp only [runAt, beginJobAt, armAt, restoreAt, Option.bind_eq_bind, Option.bind_eq_some_iff,
    pure, Option.some.injEq] at ok
  obtain ⟨⟨x, published⟩, start, ⟨y, saved⟩, ready, ⟨_, n⟩, last, u, restored, _, checked, rfl⟩ := ok
  obtain ⟨_, gate, ⟨_, a⟩, pre, ⟨_, _⟩, sw, _, loaded, rfl, rfl⟩ := start
  obtain ⟨⟨_, b⟩, post, ⟨_, _⟩, armed, _, frame, rfl, rfl⟩ := ready
  obtain ⟨rfl, first⟩ := ServicePlatformSwitchWindow.block pre
  obtain ⟨rfl, second⟩ := ServicePlatformSwitchWindow.block post
  obtain ⟨rfl, third⟩ := ServicePlatformSwitchWindow.block last
  obtain ⟨old, selected⟩ := Bool.and_eq_true_iff.mp (passed gate)
  exact .mk (eq_of_beq old) (eq_of_beq selected) first sw (eq_of_beq (passed loaded))
    second armed (eq_of_beq (passed frame)) third restored (passed checked)

end FormLang.Architecture.ServicePlatformSwitchActual
