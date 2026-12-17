import FormLang.Architecture.ServiceResidentAdvanceVisit
import FormLang.Architecture.ServiceResidentAdvanceEdges
import FormLang.Architecture.ServiceResidentAdvanceExact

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

theorem Cycle.execute (h : Cycle r u w k b) (ie : Bool) (irq : Mask.Supply) :
    drive origin ie u w irq k (beginAt v a.first (Echo.cursor a) a.out) = some b ∧ Final b := by
  cases h with
  | @accepted price s y exchange _ passage =>
    obtain ⟨wire, stop⟩ := exchange.execute ie irq
    have path := drive_wire wire
    change s.pc = 0x11e541 ∨ s.pc = 0x11eb05 at stop
    rw [show latch (.ack s) = .scan s (start s) by rw [latch, ite_eq_left stop]] at path
    exact ⟨append path (drive_scan passage.route.path origin ie u w irq s), terminal gs y⟩
  | refused exchange =>
    obtain ⟨wire, stop⟩ := exchange.execute ie irq
    exact ⟨drive_wire wire, stop⟩

theorem Cycle.unique (h : Cycle r u w k b) {m t'} (g : Cycle r u w m t') :
    k = m ∧ b = t' := by
  obtain ⟨p, hp⟩ := h.execute false (fun _ => none)
  obtain ⟨q, hq⟩ := g.execute false (fun _ => none)
  have eq := (exact_time q hq k).2.1.mp ⟨b, p, hp⟩
  subst m
  exact ⟨rfl, Option.some.inj (p.symm.trans q)⟩

#print axioms Cycle.execute
#print axioms Cycle.unique

end FormLang.Architecture.ServiceResidentWitnessElf.Advance
