import FormLang.Architecture.ServiceResidentAdvancePath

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
open Sys.KService Sys.KServiceSession Sys.KResident

/-- The projected NEXT payload at writer entry, without a transmission claim. -/
theorem Passage.drained (q : Passage origin x e c [] z y)
    (p : Echo.Receipt ram f nonce st d j ops x e a v bank fs t n z) :
    remaining x e = 0 ∧ c.probes = 16 ∧ c.output.mem CUR = Sys.Kernel.rec e.frame.owner ∧
    Scheduler.Table y (Sys.Kernel.rec e.frame.owner) 0 ∧ Controller.Live ram nonce e.number bank [] y ∧
    y.r 0 = 0 ∧ y.r 1 = 0 ∧ y.r 13 = 0 ∧ y.r 14 = 0 ∧
    Publish.nextBytes y = "NEXT".toUTF8.toList ++ putLE 8 e.number := by
  have h : Vacant (Echo.machine z) y (Sys.Kernel.rec e.frame.owner) (remaining x e) c := q.result
  have l : Controller.Live ram nonce e.number bank [] (Echo.machine z) :=
    { live p with pending := pending p q.source.waiting }
  have out := l.transport q.frame
  obtain ⟨r0, r1, r13, r14⟩ := h.regs
  exact ⟨h.zero, h.probes, h.cur, h.table, out, r0, r1, r13, r14, (Publish.markers out.seq).1⟩

#print axioms Passage.drained
end FormLang.Architecture.ServiceResidentWitnessElf.Advance
