import FormLang.Architecture.ServiceResidentWeaveActions

namespace FormLang.Architecture.ServiceResidentWitnessElf.Weave
open Backend.X64
open Sys.KService (Request)
open Sys.X86Trap (St)
open BootByteWalk (Bytes)
open ServicePilotLiveDecode (bytes)
open ServicePilotLoadedText (decodeAt)
open ServicePilotInvokeSafety (SafeCall entryState)
open ServicePilotTickRound (Pattern)
open ServicePilotTickSwitch (Tick Switch)
open ServicePilotTickSync (Sync)
open ServicePilotTickCold (Fresh)
open ServicePilotTickPoint (Point Inactive)
open ServicePilotWitnessElf (pilot)
open ServicePilotLoadedRun (load)
open ServicePilotPrefixTimer (view entry)
open ServiceResidentDma (reserved)
open Preemption (Device)
open Fence (Outside Alike Probes)
open Interrupt (Mark Line Change Track Cut Visit Observed Sound Located)
open Burst (put)

theorem ticks_append (ps qs : List Action) : ticks (ps ++ qs) = ticks ps + ticks qs := by
  induction ps with
  | nil => simp [ticks]
  | cons a ps ih => cases a <;> simp [ticks, ih] <;> omega

theorem count_append (ps qs : List Action) : count (ps ++ qs) = count ps + count qs := by
  induction ps with
  | nil => simp [count]
  | cons a ps ih => cases a <;> simp [count, ih] <;> omega

theorem requests_append (ps qs : List Action) :
    requests (ps ++ qs) = requests ps ++ requests qs := by
  induction ps with
  | nil => simp [requests]
  | cons a ps ih => cases a <;> simp [requests, ih]

theorem log_append (i : Nat) (ps qs : List Action) :
    log i (ps ++ qs) = log i ps ++ log (i + ticks ps) qs := by
  induction ps generalizing i with
  | nil => simp [log, ticks]
  | cons a ps ih => cases a <;> simp [log, ticks, ih, Nat.add_assoc, Nat.add_comm 1]

theorem log_length (i : Nat) (ps : List Action) : (log i ps).length = count ps := by
  induction ps generalizing i with
  | nil => rfl
  | cons a ps ih => cases a <;> simp [log, count, ih]

theorem length (ps : List Action) :
    ps.length = ticks ps + count ps + (requests ps).length := by
  induction ps with
  | nil => rfl
  | cons a ps ih => cases a <;> simp [ticks, count, requests, ih] <;> omega

#print axioms ticks_append
#print axioms count_append
#print axioms requests_append
#print axioms log_append
#print axioms log_length
#print axioms length

end FormLang.Architecture.ServiceResidentWitnessElf.Weave
