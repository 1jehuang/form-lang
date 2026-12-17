import FormLang.Architecture.ServiceResidentAdvanceCut

namespace FormLang.Architecture.ServiceResidentWitnessElf.Advance
open Backend.X64
open ServicePilotLiveDecode (bytes)
open ServicePilotWirePoll (Status)
open ServiceResidentWipe
open Sys.KResident (Entry)
open Packet (Code)
open Sys.KReady.Progress (Call Invocation maskFlag Fragment Round)
open Sys.Kernel (CUR)
variable {ram f nonce st d j ops x e a v bank fs t n z}
variable {origin : XSt} {c : Call} {gs : List Entry} {y : XSt}
variable {u w : Status} {k : Nat} {b : Phase}
variable {r : Visit ram origin f nonce st d j ops x e c gs a v bank fs t n z}

theorem lifted (r : Visit ram origin f nonce st d j ops x e c gs a v bank fs t n z)
    {ie i left ph s}
    (p : Refusal.Cut origin v ie u w a.first (Echo.cursor a) a.out i left ph s) :
    Cut r ie u w i left (latch ph) s := by
  obtain ⟨clean, held, sent⟩ := p.clean r.receipt.sent.origin
  refine ⟨?_, p.status, p.data, sent, clean, held, fun q h _ _ => p.memory q h, ?_, ?_⟩
  · cases ph with
    | ack z => rw [latch]; split <;> exact p.seen
    | _ => exact p.seen
  · cases ph with
    | ack z => rw [latch]; split <;> exact p.wipe
    | _ => exact p.wipe
  · intro u' w' irq hu hw
    exact drive_wire (p.replay u' w' irq hu hw)

#print axioms lifted

end FormLang.Architecture.ServiceResidentWitnessElf.Advance
