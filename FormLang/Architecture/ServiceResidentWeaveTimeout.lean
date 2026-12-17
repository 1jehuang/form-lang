import FormLang.Architecture.ServiceResidentWeaveClearing
import FormLang.Architecture.ServiceResidentWeavePrice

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
variable {ram mem : Bytes} {s : ServicePilotHistory.Setup} {q : Request} {u v : St}
  {c next z o out x y w : XSt} {dev : Device} {b n k pc i j left : Nat}
  {tick : Tick} {a h e : Mark} {cl : SafeCall ram s c q next b u z o n}
variable {t : Action} {ps qs : List Action} {ds es : List Hardware.ServiceDma.Reply}
variable {pulses : List ServiceResidentBus.Pulse} {answers : List Hardware.ServiceDma.Reply}
  {nonce : Nat} {item : Sys.KResident.Entry} {rep : Resume.Report} {stop : XSt}
  {job : Visit ram dev q rep.target.cpu out n u z next o v w}

/-- In the fixed resident projection the third tick retires even at RET. -/
theorem Paid.timeout (call : Paid (rep := rep) pulses answers nonce item job)
    (path : Play ram dev.setup (Interrupt.start dev.setup rep.target.cpu q u) ps h ds)
    (two : count ps = 2) (t : Tick) :
    (¬ ∃ e es, Step ram dev.setup h (.irq t) e es) ∧
    ∃ stop, Expiration.AtGate ram dev.setup h t.irr stop ∧
      Expiration.Shutdown ram (history pulses ps) (answers ++ ds) nonce item rep stop ∧
      ∀ y, Expiration.AtGate ram dev.setup h t.irr y → stop = y := by
  have cost : h.credit + count ps = 3 := path.cost.2.1
  rw [two] at cost
  have one : h.credit = 1 := Nat.add_right_cancel cost
  have live := path.live (Live.of_visit job)
  obtain ⟨stop, gate⟩ := live.retire one t
  exact ⟨(live.expires one t).2, stop, gate, call.shutdown path gate,
    fun _ other => stop_unique (tick := t) gate other⟩

#print axioms Paid.timeout
end FormLang.Architecture.ServiceResidentWitnessElf.Weave
