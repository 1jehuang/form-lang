import FormLang.Architecture.ServiceResidentConformInput

namespace FormLang.Architecture.ServiceResidentWitnessElf.Conform
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S machine)
open Sys.KResident (Header Batch Entry)
open Circulate (Row End invoice)
open Roundtrip (Port Turn Session Safe Final Leg Result)
open ServiceResidentBus (Pulse ticks)
open Bootstrap (Source log Endpoint Released)
open ServiceResidentWipe
open Sys.KResident (Dialogue play readBatch readBatch_iff readHeader readHeader_iff bank)
open Sys.KServiceSession (Frame)
open Sys.KService (Bank)
open Sys.KReady.Progress (Call maskFlag maskOrder seed_drain maskOrder_mem)

private theorem idle_call {i m : Nat} (hi : i < 16) (zero : m = 0) :
    ∃ c : Call, Sys.KReady.Progress.Invocation 16 64 (Sys.Kernel.rec i) (maskFlag m) c ∧
      c.output.regs 20 = 0 := by
  subst m
  obtain ⟨xs,last,drain,_⟩ := seed_drain hi (maskFlag 0)
  have ordered : xs.map Call.owner = maskOrder i 0 := (drain.finished hi).ordered
  obtain ⟨frag,miss⟩ := drain
  cases xs with
  | nil => cases frag with | stop inv => exact ⟨last,inv,miss⟩
  | cons c cs =>
    have bit := (maskOrder_mem hi).mp (show c.owner ∈ maskOrder i 0 from
      ordered ▸ List.mem_cons_self)
    simp at bit

/-- The zero-mask pass is a real scan, not a change of initial cursor.
Replay it from the incoming ring and compare the two 286-step endpoints. -/
theorem vacant_cursor {ram origin h n s x i j y c}
    (b : Circulate.Boundary ram origin h n s [] x) (_lt : j < 16)
    (v : Advance.Vacant x y (Sys.Kernel.rec j) (x.r 13) c)
    (ring : Scheduler.Active x (Sys.Kernel.rec i) (x.r 13)) : j = i := by
  obtain ⟨a,ha,ptr⟩ := ring.index
  have hi : i < 16 := by unfold Sys.Kernel.rec at ptr; omega
  obtain ⟨c',inv,miss⟩ := idle_call hi v.zero
  obtain ⟨y',w⟩ := Advance.empty b.armed.code b.armed.sp b.armed.zero b.ports ring inv miss
  have same : y = y' := congrArg Advance.State.cpu
    (Option.some.inj (v.path.path.symm.trans w.path.path))
  subst y'
  have eq := v.table.cursor.symm.trans w.table.cursor
  unfold Sys.Kernel.rec at eq
  omega

#print axioms vacant_cursor

end FormLang.Architecture.ServiceResidentWitnessElf.Conform
