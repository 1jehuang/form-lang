import FormLang.Architecture.ServiceResidentIssueDispatch

/-! Ordered live account decisions and guest service from the first accepted
intake through STOP. Only the reviewed, stopped, nonempty stream gets this
continuation. IRQ supply remains explicit at the relay. Later packet loading,
publication and the controller loop still use projected effects. -/
namespace FormLang.Architecture.ServiceResident.Grant
open Backend.X64 Sys.KResident Sys.KResident.Review ServiceResidentWitnessElf

def IssuedStream (mem : BootByteWalk.Bytes) (x : XSt) : Prop :=
  ∀ {hdr initial h m xs u n}, start? hdr initial = some (h,m) → Approved h h.start m xs u n →
    ∃ bs t, Verified h m xs u n bs t ∧
      ∀ f st tail (limit : Nat), 16*limit < 2^64 →
        ∃ j ops tag, Raw.Receipt mem x f st (offered t.input tail) limit j ops tag ∧
          Raw.Samples st limit j ops tag ∧ Observed mem x f st j ops tag h bs t m n ∧
          Submitted mem x f st (offered t.input tail) j ops tag h bs t u n ∧
          (tag = .stopped → ∀ b rest, bs = b::rest →
            ∃ p lo hi, Issue.Dispatch mem x f st (offered t.input tail) j h b rest t u n p lo hi) ∧
          (st = (fun _ => 0x21) → xs.length < limit →
            j = t.input.length + t.output.length ∧ ops = Traffic.schedule h bs ∧ tag = .stopped)

theorem execute_issued (mem : BootByteWalk.Bytes) (cpu : XSt) (plan : ServicePilotProbeBoot.Plan) :
    ∃ x, Startup.Run mem cpu plan x ∧ Nonce.Shared.Contract mem x ∧
      Enroll.Fabric.Contract mem x ∧ Done.Bus.Contract mem x ∧
      (∀ f st d limit, 16*limit < 2^64 → ∃ j ops tag,
        Raw.Receipt mem x f st d limit j ops tag ∧ Done.Linked mem x st d j ops tag) ∧
      SubmittedStream mem x ∧ Submit.Contract mem x ∧
      Relay.Contract mem x ∧ ContinuousRun mem x ∧ GuardedRun mem x ∧ PacketRun mem x ∧
      IssuedStream mem x := by
  obtain ⟨x,boot,bus,header,device,raw,stream,receive,contract,cont,guards,packets⟩ :=
    execute_packets mem cpu plan
  refine ⟨x,boot,bus,header,device,raw,stream,receive,contract,cont,guards,packets,?_⟩
  intro hdr initial h m xs u n start ok
  obtain ⟨bs,t,v,go⟩ := stream start ok
  refine ⟨bs,t,v,?_⟩
  intro f st tail limit fit
  obtain ⟨j,ops,tag,r,samples,obs,a,ready⟩ := go f st tail limit fit
  refine ⟨j,ops,tag,r,samples,obs,a,?_,ready⟩
  rintro rfl b rest rfl
  obtain ⟨p,lo,hi,path⟩ := packets a
  exact ⟨p,lo,hi,Issue.dispatch boot path v (Enroll.whole v.run r obs).2⟩

#print axioms IssuedStream
#print axioms execute_issued
end FormLang.Architecture.ServiceResident.Grant
