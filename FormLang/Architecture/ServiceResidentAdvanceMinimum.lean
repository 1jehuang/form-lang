import FormLang.Architecture.ServiceResidentAdvanceVisit
import FormLang.Architecture.ServiceResidentRefusalMinimum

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

theorem Visit.first_error (r : Visit ram origin f nonce st d j ops x e c gs a v bank fs t n z)
    (w : Status) (err : u a.first &&& 0x1e ≠ 0) :
    ∃ base, Cycle r u w 20542 (.wire (.post (.scrub base (Done.last base false)))) ∧
      base.reads = a.first + 1 ∧ base.rx = Echo.cursor a ∧ base.sent = a.out := by
  obtain ⟨base, h, cursors⟩ := Refusal.first_error r.anchor r.receipt.sent.origin w
    a.first (Echo.cursor a) a.out err
  exact ⟨base, .refused h, cursors⟩

theorem Visit.silence (r : Visit ram origin f nonce st d j ops x e c gs a v bank fs t n z)
    (w : Status) :
    ∃ base, Cycle r (fun _ => 0) w 8020537 (.wire (.post (.scrub base (Done.last base false)))) ∧
      base.reads = a.first + 1000000 ∧ base.rx = Echo.cursor a ∧ base.sent = a.out := by
  obtain ⟨base, h, cursors⟩ := Refusal.silence r.anchor r.receipt.sent.origin w
    a.first (Echo.cursor a) a.out
  exact ⟨base, .refused h, cursors⟩

#print axioms Visit.first_error
#print axioms Visit.silence
end FormLang.Architecture.ServiceResidentWitnessElf.Advance
