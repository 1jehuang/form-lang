import FormLang.Architecture.ServiceResidentInterruptBoundary
import FormLang.Architecture.ServiceResidentInterruptInterrupts
import FormLang.Architecture.ServiceResidentInterruptResume

namespace FormLang.Architecture.ServiceResidentWitnessElf.Interrupt
open Backend.X64
open Sys.KService (Request)
open Sys.X86Trap (St)
open BootByteWalk (Bytes)
open ServicePilotLiveDecode renaming Trace → Live
open ServicePilotInvokeSafety (SafeCall entryState attempt Checked Private)
open ServicePilotTickReplay (Segment Match)
open ServicePilotTickSync (Sync)
open ServicePilotTickRound (Pattern)
open ServicePilotTickSwitch (Tick Switch)
open ServicePilotTickPrefix (One Two)
open ServicePilotNormal (guest)
open ServiceResidentWipe
open ServiceResidentDma (reserved)
open Preemption (Device Invocation Template Path Reference)
open Fence (Outside Alike Probes)
open ServicePilotTickPoint (Point Inactive)
open ServicePilotLiveDecode (Text bytes)
open ServicePilotGuestDecode (leave decodeInt)
open ServicePilotCallWarm (prime)
open ServicePilotLoadedText (decodeAt ingress)
variable {ram : Bytes} {s : ServicePilotHistory.Setup} {q : Request} {u v v' : St}
  {c next z o out g x y t w x' : XSt} {dev : Device} {b n m k pc p i j budget : Nat}
  {tick d : Tick} {r : Pattern n}
variable {cl : SafeCall ram s c q next b u z o n} {a h l e : Mark} {ts ls rs : List (Nat × Tick)}

variable {job : Visit ram dev q c out n u z next o v w}

theorem Cut.balance (cut : Cut job a ls rs) :
    a.cpu.m.mem (BootPair.token false + 40) + elapsed (dev.plan n) a.index = 3 ∧
    a.credit = rs.length + 1 + (2 - (dev.plan n).count) ∧
    elapsed (dev.plan n) a.index = ls.length := by
  obtain ⟨_, debit, bounds⟩ := cut.before.bounds
  have logged := elapsed_at cut.plan (fun z hz => (bounds z hz).2) cut.future
  refine ⟨?_, ?_, logged⟩
  · rw [cut.safe.1.timer.budget, logged]
    exact debit
  · have remaining := cut.after.bounds.2.1
    change 3 - (dev.plan n).count + rs.length = a.credit at remaining
    have := (dev.plan n).bound
    omega

theorem Cut.no_overrun (cut : Cut job a ls rs) :
    drive (n - a.index + 1) a.pc a.cpu = none := by
  cases run : drive (n - a.index + 1) a.pc a.cpu with
  | none => rfl
  | some pair =>
    obtain ⟨p, x⟩ := pair
    have := cut.safe.1.capped run
    omega

#print axioms Cut.balance
#print axioms Cut.no_overrun

end FormLang.Architecture.ServiceResidentWitnessElf.Interrupt
