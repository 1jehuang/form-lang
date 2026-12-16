import FormLang.Architecture.ServiceResidentSubmitAttain
import FormLang.Architecture.ServiceResidentSubmitCompare
import FormLang.Architecture.ServiceResidentSubmitRefuse

/-! Approved nonempty first turns use the reached packet buffer and scheduler
CALL. The first sweep and remaining controller body retain their projected
contracts. This is not an instruction refinement of the full C loop. -/
namespace FormLang.Architecture.ServiceResident.Grant
open Backend.X64 Sys.KResident Sys.KResident.Review ServiceResidentWitnessElf
open ServicePilotWirePoll (Status)

structure Submitted (mem : BootByteWalk.Bytes) (x : XSt) (f : Controller.Inputs)
    (st d : Status) (j : Nat) (ops : List Traffic.Op) (tag : Raw.Tag)
    (h : Header) (bs : List Batch) (t : Stream.Trace) (u : State) (n : Book) : Prop extends
    Serviced mem x f st d j ops tag h bs t u n where
  packets : tag = .stopped → ∀ b rest, bs = b::rest →
    ∃ p lo hi, Submit.Delivery mem x f st d j h b rest t u n p lo hi

abbrev SubmittedStream (mem : BootByteWalk.Bytes) (x : XSt) : Prop :=
  ∀ {hdr initial h m xs u n}, start? hdr initial = some (h,m) → Approved h h.start m xs u n →
    ∃ bs t, Verified h m xs u n bs t ∧
      ∀ f st tail (limit : Nat), 16*limit < 2^64 →
        ∃ j ops tag, Raw.Receipt mem x f st (offered t.input tail) limit j ops tag ∧
          Raw.Samples st limit j ops tag ∧ Observed mem x f st j ops tag h bs t m n ∧
          Submitted mem x f st (offered t.input tail) j ops tag h bs t u n ∧
          (st = (fun _ => 0x21) → xs.length < limit →
            j = t.input.length + t.output.length ∧ ops = Traffic.schedule h bs ∧ tag = .stopped)

theorem execute_submitted (mem : BootByteWalk.Bytes) (cpu : XSt) (plan : ServicePilotProbeBoot.Plan) :
    ∃ x, Startup.Run mem cpu plan x ∧ Nonce.Shared.Contract mem x ∧
      Enroll.Fabric.Contract mem x ∧ Done.Bus.Contract mem x ∧
      (∀ f st d limit, 16*limit < 2^64 → ∃ j ops tag,
        Raw.Receipt mem x f st d limit j ops tag ∧ Done.Linked mem x st d j ops tag) ∧
      SubmittedStream mem x := by
  obtain ⟨x,boot,bus,header,device,raw,stream⟩ := execute_interleaved mem cpu plan
  refine ⟨x,boot,bus,header,device,raw,?_⟩
  intro hdr initial h m xs u n start ok
  obtain ⟨bs,t,v,go⟩ := stream start ok
  refine ⟨bs,t,v,?_⟩
  intro f st tail limit fit
  obtain ⟨j,ops,tag,r,samples,obs,a,ready⟩ := go f st tail limit fit
  refine ⟨j,ops,tag,r,samples,obs,⟨a,?_⟩,ready⟩
  rintro rfl b rest rfl
  obtain ⟨p,lo,hi,search⟩ := a.more rfl (by simp)
  exact ⟨p,lo,hi,Submit.delivery boot search v (Enroll.whole v.run r obs).2⟩

#print axioms Submitted
#print axioms execute_submitted
end FormLang.Architecture.ServiceResident.Grant
