import FormLang.Architecture.ServiceResidentAdvanceWindow

namespace FormLang.Architecture.ServiceResidentWitnessElf.Advance
open Backend.X64
open ServicePilotLiveDecode (bytes)
open ServicePilotWirePoll (Status)
open ServiceResidentWipe
open Sys.KResident (Entry)
open Packet (Code)
open Sys.KReady.Progress (Call Invocation maskFlag Fragment Round)
open Sys.Kernel (CUR)

theorem amended {a nonce st j ops e u l k} (old : Transmit.Slot.Valid a nonce st j ops e)
    (tx : Traffic.Walk u a.first (Traffic.send (e.bytes nonce)) l true (Traffic.send (e.bytes nonce)))
    (rx : Traffic.Walk u l (Traffic.receive (e.ack nonce)) k true (Traffic.receive (e.ack nonce))) :
    Transmit.Slot.Valid (amend a l k) nonce (graft a.first st u) k ((amend a l k).ops nonce e) e := by
  have start : a.first ≤ l := Nat.le_trans (Nat.le_add_right _ _)
    (Nat.le_trans (Nat.le_add_right _ _) (Transmit.sent tx).2.2.1)
  exact ⟨ServiceResident.Abort.causal old.pre (fun _ _ h => ite_eq_left h),
    ServiceResident.Abort.causal tx (fun _ h _ => fresh h),
    ServiceResident.Abort.causal rx (fun _ h _ => fresh (Nat.le_trans start h)),
    [], (List.append_nil _).symm, .done _⟩

#print axioms amended

end FormLang.Architecture.ServiceResidentWitnessElf.Advance
