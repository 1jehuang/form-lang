import FormLang.Architecture.ServicePlatformPaidTerminal
import FormLang.Architecture.ServicePlatformTerminalReply

namespace FormLang.Architecture.ServicePlatformPaidReply
open BootByteWalk Hardware
open Sys.KBootPages (Tenant)
open Sys.X86Trap (St)
open BootSerialReturn (S)
open ServicePlatformDma (Schedule Batch)
open ServicePlatformPaidTerminal (run recover)
open ServicePlatformTerminalReply (release accepted)
open ServicePlatformDoneStep (Path)
open ServicePlatformDoneLive (start)

variable {initial ram : Bytes} {scratch : St} {gf lsr : Nat → Nat} {s : Schedule}
  {last : Batch} {t : Tenant} {f n g l i : Nat} {u : S} {rs : List ServiceDma.Reply}

/-- Both released bytes answer the original requests, before either dispatch. -/
theorem native (h : ServicePlatform.Handoff initial ram)
    (ok : run ram scratch gf lsr s last t f n g l i = some (u,rs)) :
    ∃ a d, release u = some (some a,some d) ∧
      ServicePlatformRun.Native .a (ServicePlatformRun.payload ram .a) a ∧
      ServicePlatformRun.Native .b (ServicePlatformRun.payload ram .b) d := by
  obtain ⟨_,_,_,_,_,_,_,_,_,c,_⟩ := recover h ServiceModeSwitch.witness ServiceResume.silent ok gf
  obtain ⟨a,d,ea,ed,na,nd⟩ := ServicePlatformRun.response h c.report.released
  exact ⟨a,d,by rw [accepted c.report,← ea,← ed],na,nd⟩

/-- Strict DONE prefixes on the original oracle cannot release a reply. -/
theorem earlier (h : ServicePlatform.Handoff initial ram)
    (ok : run ram scratch gf lsr s last t f n g l i = some (u,rs))
    {r : ServicePlatformFinalRun.End} {v : S} {j : Nat}
    (prior : ServicePlatformPaidRun.run ram scratch gf lsr s last t f n g l = some r)
    (pre : Path lsr (start r) v j) (lt : j < i) : release v = none := by
  obtain ⟨good,same,_,p,_,_,e,_,_,c,_,_,rfl,_,rfl,_,rfl⟩ :=
    recover h ServiceModeSwitch.witness ServiceResume.silent ok gf
  have paid : ServicePlatformPaidRun.run ram scratch gf good s last t 60 n 62 l = some e := by
    rw [c.exact, ite_eq_left ⟨rfl,rfl,rfl,rfl⟩]
  obtain ⟨_,cut,tail⟩ := ServicePlatformDoneCuts.split c.report.trace j (Nat.le_of_lt lt)
  obtain ⟨original,moved⟩ := ServicePlatformPaidTransfer.cut paid cut (other := lsr)
    (fun q hq => (same q (Nat.lt_of_lt_of_le hq (ServicePlatformSerialSuffix.bounds tail).1)).symm)
  obtain rfl := Option.some.inj (original.symm.trans prior)
  rw [ServicePlatformDoneCuts.unique pre moved]
  exact ServicePlatformTerminalReply.earlier c.report cut lt

#print axioms native
#print axioms earlier
end FormLang.Architecture.ServicePlatformPaidReply
