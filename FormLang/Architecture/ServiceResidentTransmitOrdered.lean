import FormLang.Architecture.ServiceResidentTransmitBoot
import FormLang.Architecture.ServiceResidentTransmitWalk

namespace FormLang.Architecture.ServiceResidentWitnessElf.Transmit
open Backend.X64
open Dispatch.Low (touch)
open Packet (Code)
open Scrub.Low (byte)
open Sys.KResident (Entry)
open ServicePilotWirePoll (Status)
private theorem withPorts {P es xs} (rows : Packet.Each P es xs)
    (ports : Packet.Each Has es xs) : Packet.Each (fun x e => P x e ∧ Ports x) es xs := by
  induction rows with
  | nil => exact .nil
  | cons row _ ih =>
    cases ports with
    | cons p rest => exact .cons ⟨row, p⟩ (ih rest)

/-- Match verified publications to live UART operands in the fixed 64-bit projection. -/
theorem occurrences {ram cpu plan x ie st d irq q v replies h b y inputs bs t u n j last rs xs a k}
    (r : Issue.Result ram x inputs h b bs t u n st j y v last rs xs a k)
    (boot : Startup.Run ram cpu plan x)
    (actual : Relay.execute x ie st d irq q = some (.active v,replies))
    (stop : Relay.Terminal (.active v)) (pick : Submit.Picked h b y v) :
    Packet.Each (fun x e => Answer.Verified ram inputs h.nonce x e ∧ Ports x) t.entries xs ∧
      Reclaim.Object last.m.mem ∧ Ports last := by
  obtain ⟨rows, code⟩ := r.answers boot actual pick
  obtain ⟨ports, final⟩ := ordered r.path (booted boot actual stop pick)
  exact ⟨withPorts rows ports, code, final⟩

#print axioms occurrences

end FormLang.Architecture.ServiceResidentWitnessElf.Transmit
