import FormLang.Architecture.ServiceResidentDonePaid

/-! The projected CALL reaches a real poll, a stalled or infinite wait,
a cleaned return, or the search for a nonempty batch. Search and later
controller work remain separate from these live instruction semantics. -/
namespace FormLang.Architecture.ServiceResident.Grant
open Backend.X64 Sys.KResident Sys.KResident.Review ServiceResidentWitnessElf
open ServicePilotWirePoll (Status)

structure Finalized (mem : BootByteWalk.Bytes) (x : XSt) (f : Controller.Inputs)
    (st d : Status) (j : Nat) (ops : List Traffic.Op) (tag : Raw.Tag)
    (h : Header) (bs : List Batch) (t : Stream.Trace) (u : State) (n : Book) : Prop extends
    Masked mem x f st d j ops tag h bs t u n where
  launch : Done.Linked mem x st d j ops tag
  stop : tag = .stopped → bs = [] → ∃ s lo hi, Done.Paid mem x f st d j h t u n s lo hi

/-- Chosen before any status tape, suffix, or schedule. The external
history changes neither the selected accounts nor their charged work. -/
abbrev FinalStream (mem : BootByteWalk.Bytes) (x : XSt) : Prop :=
  ∀ {hdr initial h m xs u n}, start? hdr initial = some (h,m) → Approved h h.start m xs u n →
    ∃ bs t, Verified h m xs u n bs t ∧
      ∀ f st tail (limit : Nat), 16*limit < 2^64 →
        ∃ j ops tag, Raw.Receipt mem x f st (offered t.input tail) limit j ops tag ∧
          Raw.Samples st limit j ops tag ∧ Observed mem x f st j ops tag h bs t m n ∧
          Finalized mem x f st (offered t.input tail) j ops tag h bs t u n ∧
          (st = (fun _ => 0x21) → xs.length < limit →
            j = t.input.length + t.output.length ∧ ops = Traffic.schedule h bs ∧ tag = .stopped)

theorem execute_done (mem : BootByteWalk.Bytes) (cpu : XSt) (plan : ServicePilotProbeBoot.Plan) :
    ∃ x, Startup.Run mem cpu plan x ∧ Nonce.Shared.Contract mem x ∧
      Enroll.Fabric.Contract mem x ∧
      (∀ f st d limit, 16*limit < 2^64 → ∃ j ops tag,
        Raw.Receipt mem x f st d limit j ops tag ∧ Done.Linked mem x st d j ops tag) ∧
      FinalStream mem x := by
  obtain ⟨x,boot,bus,contract,stream⟩ := execute_masked mem cpu plan
  refine ⟨x,boot,bus,contract,?_,?_⟩
  · intro f st d limit fit
    obtain ⟨j,ops,tag,r⟩ := Raw.run boot.armed f st d limit fit
    have set := Prime.setup boot
    exact ⟨j,ops,tag,r,Done.linked boot (Enroll.linked boot set r (Nonce.linked boot set r))⟩
  intro hdr initial h m xs u n start ok
  obtain ⟨bs,t,v,go⟩ := stream start ok
  refine ⟨bs,t,v,?_⟩
  intro f st tail limit fit
  obtain ⟨j,ops,tag,r,samples,obs,a,ready⟩ := go f st tail limit fit
  refine ⟨j,ops,tag,r,samples,obs,⟨a,Done.linked boot a.header,?_⟩,ready⟩
  rintro rfl rfl
  exact Done.paid boot a

#print axioms execute_done
end FormLang.Architecture.ServiceResident.Grant
