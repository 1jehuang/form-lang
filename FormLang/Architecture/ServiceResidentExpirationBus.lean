import FormLang.Architecture.ServiceResidentExpirationOrigin

namespace FormLang.Architecture.ServiceResidentWitnessElf.Expiration
open Backend.X64
open Sys.KService (Request Bank)
open Sys.KResident (Entry)
open Sys.X86Trap (St)
open BootByteWalk (Bytes)
open ServicePilotLiveDecode renaming Trace → Live
open ServicePilotLiveDecode (bytes)
open ServicePilotInvokeSafety (SafeCall entryState)
open ServicePilotTickReplay (Segment)
open ServicePilotTickRound (Pattern)
open ServicePilotTickSwitch (Tick)
open ServicePilotTickPrefix (One Two)
open ServicePilotTickPoint (Point)
open ServiceResidentWipe (Cleared wipe)
open ServicePilotWitnessElf (pilot)
open ServicePilotLoadedRun (load)
open ServicePilotPrefixTimer (view entry)
open Preemption (Device Template)
open Fence (Outside Alike Probes)
open Interrupt (Mark Line Change Track Cut Visit Observed start events elapsed)
open ServiceResidentBus (Pulse Sense executeAt ticks faithful)
open ServiceResidentWipe.Scrub (S)
open Hardware.ServiceDma (Reply)
variable {ram mem : Bytes} {cpu : XSt} {before after : List Pulse}
  {ans replies : List Reply} {ie : Bool} {read : Sense} {u : S}

/-- The terminal register file is independent of what was wiped. A bad
nonzero scan is distinct from timer failure; neither is service success. -/
def Output (u : S) (status : Nat) : Prop :=
  (status = 0x11 ∨ status = 0x12) ∧ u.pc = 0x11e0b0 ∧
  u.out = some (0xf4,status) ∧ u.zf = true ∧ u.df = false ∧ u.ie = false ∧
  ∀ i, i < 16 → u.r i = if i = 0 then status else if i = 4 then 0x11b020 else 0

/-- Only the restored view executes mixed page-table, bus and CPU pulses.
The refusal starts at failed directly and does not use the controller RET. -/
abbrev Cleanup (ram : Bytes) (before : List Pulse) (replies : List Reply) (cpu : XSt) :=
  Outer.Post ram (ServiceResidentBus.events before) replies cpu 0x100629 false 20521

/-- For partial executions compare the actual live store prefix, not the
CPU input at the start of erasure. A missing read need not reach OUT. -/
structure Snapshot (ram : Bytes) (before : List Pulse) (replies : List Reply)
    (cpu : XSt) (after : List Pulse) (u : S) (mem : Bytes) (ans : List Reply) : Prop where
  frame : ServiceResidentBus.Frame cpu 20521 after u mem ans
  probes : Probes ram (before ++ after) (replies ++ ans) mem
  cleared : 10254 ≤ ticks after → Cleared mem
  exit : u.out ≠ none → Cleared mem ∧ ∃ status, Output u status

end FormLang.Architecture.ServiceResidentWitnessElf.Expiration
