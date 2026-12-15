import FormLang.Architecture.ServicePilotTickWindow
import FormLang.Architecture.ServicePilotTickAgreement
import FormLang.Architecture.ServicePilotSession

/-! Completed volatile pilot exchanges with charged calls. Only the reset and
wire are shared. The final scan runs on the charged history's own state. -/
namespace FormLang.Architecture.ServicePilotTickSuccess
open Backend.X64 (XSt)
open Sys.KServiceWindow (Packet)
open ServicePilotHistory (Schedule)
open ServicePilotRecurring (counter)
open ServicePilotBootWindow (port offered)
open ServicePilotWireWindow (Dialog Bytes peer)
open ServicePilotWirePoll (Status Within)
open ServicePilotSession (Session exchange after report)
open ServicePilotFinalScan (Post Output successRoute)
open ServicePilotReceiptHeader (message)
open ServicePilotTickHistory (Plans)

structure Evidence (s : Status) (d : Dialog) (mid' y' y : XSt) (p o : Output) : Prop where
  terminal : Post y' 1 (counter mid') 1 (after s d) p
  count : counter y' = counter y
  trace : report y' s d = report y s d
  status : p.status = o.status
  reads : p.reads = o.reads
  registers : ∀ q, q < 16 → p.out.r q = o.out.r q
  accounting : (report y' s d).reads = p.reads
  bounded : (exchange s d).next + p.reads ≤ 1681000000
  diagnostic : (report y' s d).emitted <+: message true (counter y')
  receipt : p.status = 16 ↔ (report y' s d).emitted = message true (counter y')

variable {ram : BootByteWalk.Bytes} {x w mid y : XSt} {f : Schedule} {s : Status}
  {bs : Bytes} {ps : List Packet} {d : Dialog} {k l : Nat} {o : Output}

/-- No fairness assumption for the diagnostic, including partial timeouts. -/
theorem transport (h : Session ram x f s bs ps d w mid y k l o) (plans : Plans) :
    ∃ mid' y' n e p, ServicePilotTickWindow.Run ram x f plans (offered ps) w mid' y' n e ∧
      Evidence s d mid' y' y p o := by
  obtain ⟨mid',y',n,e,r⟩ := ServicePilotTickWindow.from_reset h.machine.reset h.machine.initial f plans (offered ps)
  have cnt := r.count.trans h.machine.count.symm
  have post := ServicePilotFinalScan.terminal y' 1 (counter mid') 1 (after s d)
  have guard := r.guard.trans h.machine.guard.symm
  have old := h.terminal
  rw [← guard] at old
  obtain ⟨obs,regs⟩ := post.agree old
  obtain ⟨reads,status⟩ := Prod.mk.inj obs
  have success : successRoute 1 (counter mid') 1 = true := by
    rw [guard,successRoute,h.route]; rfl
  have trace := (ServicePilotTickAgreement.terminal cnt 1 (counter mid') 1 (after s d)).2.2
  rw [success] at trace
  change report y' s d = report y s d at trace
  refine ⟨mid',y',n,e,_,r,post,cnt,trace,status,reads,regs,?_,?_,?_,?_⟩
  · rw [trace,reads,h.reads]
  · rw [reads]; exact h.bounded
  · rw [trace,cnt]; exact h.diagnostic
  · rw [status,trace,cnt]; exact h.receipt

theorem execute (ram : BootByteWalk.Bytes) (x : XSt) (f : Schedule) (plans : Plans)
    (fair : Within s 1000000) (six : ps.length = 6) (suffix : Bytes) :
    ∃ d w mid y k l o mid' y' n e p,
      Session ram x f s (peer 6 ps ++ suffix) ps d w mid y k l o ∧
      ServicePilotTickWindow.Run ram x f plans (offered ps) w mid' y' n e ∧ Evidence s d mid' y' y p o ∧
      d.unread = suffix ∧ p.status = 16 ∧
      counter y' = 4 + (ServicePilotMailbox.calls port (offered ps)).length ∧
      (report y' s d).emitted = message true (counter y') := by
  obtain ⟨d,w,mid,y,k,l,o,h,tail,ok,_⟩ := ServicePilotSession.execute ram x f fair six suffix
  obtain ⟨mid',y',n,e,p,r,a⟩ := transport h plans
  have status := a.status.trans ok
  exact ⟨d,w,mid,y,k,l,o,mid',y',n,e,p,h,r,a,tail,status,r.count,a.receipt.mp status⟩

#print axioms transport
#print axioms execute
end FormLang.Architecture.ServicePilotTickSuccess
