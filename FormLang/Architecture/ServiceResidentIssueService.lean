import FormLang.Architecture.ServiceResidentIssueCarry

namespace FormLang.Architecture.ServiceResidentWitnessElf.Issue
open Backend.X64
open Dispatch.Low (touch)
open Scrub.Low (byte)
open Admission (account bankLayout)
open Gate (S)
open Packet (data Code)
open Sys.KService (Request Response)
open ServiceResidentStage (Handoff)
open Sys.KResident (Entry)

/-- The service part starts on the actual terminal CPU w, including its
caller scratch and live registers. Reject and cancel do not invoke a guest.
The count here excludes the issue path itself and is not elapsed time. -/
inductive Service (ram : BootByteWalk.Bytes) (w : XSt) (d : Preemption.Device) :
    Admission.Decision → Response → XSt → Nat → Prop where
  | reject : Service ram w d .reject .rejected w 0
  | cancel : Service ram w d .cancel .cancelled w 0
  | invoke {q c u z out n y} : Handoff q w c →
      Preemption.Invocation ram q c d u z out n →
      ServiceResidentReset.Complete q w c out y →
      Service ram w d (.run q) (Guest.Low.Wrapper.response y) (ServicePilotRestoreRaw.raw y c.m.mem)
        (ServiceResidentStage.cost q.code.length + (n+3) + 4126)

variable {ram f nonce n s t fs x e v k y w}

theorem Execution.invoke (a : Execution x e y w) (o : Packet.Origin ram f nonce x e)
    (d : Controller.Delivery ram f nonce n s t fs x e v k) :
    ∃ b j, Service ram w (f n) (choice x e) e.response b j := by
  have response : e.response = (choice x e).result := d.post.result
  rw [response]
  cases eq : choice x e with
  | reject => exact ⟨_,_,.reject⟩
  | cancel => exact ⟨_,_,.cancel⟩
  | run q =>
    obtain ⟨_,ready,fresh,paid⟩ := a.live o d
    obtain ⟨c,u,z,out,steps,b,hand,guest,reset⟩ := Preemption.invoke (paid _ eq) ready
      (a.regs.1.trans d.before.sp) fresh (a.paid _ eq).2.1 (f n)
    change ∃ b j, Service ram w (f n) (.run q) (ServiceResidentCalls.expected q) b j
    rw [← reset.answer]
    exact ⟨_,_,.invoke hand guest reset⟩

#print axioms Execution.invoke

end FormLang.Architecture.ServiceResidentWitnessElf.Issue
