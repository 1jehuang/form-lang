import FormLang.Architecture.ServiceResidentInterleaveSearch
import FormLang.Architecture.ServiceResidentInterleaveStopped

/-! The fixed resident prefix arbitrates on CPU boundaries from CALL
through the first mask and, for STOP, the actual terminal OUT. A nonempty
selection hands its live marked image to the projected controller. -/
namespace FormLang.Architecture.ServiceResident.Grant
open Backend.X64 Sys.KResident Sys.KResident.Review ServiceResidentWitnessElf
open ServicePilotWirePoll (Status)

structure Serviced (mem : BootByteWalk.Bytes) (x : XSt) (f : Controller.Inputs)
    (st d : Status) (j : Nat) (ops : List Traffic.Op) (tag : Raw.Tag)
    (h : Header) (bs : List Batch) (t : Stream.Trace) (u : State) (n : Book) : Prop extends
    Finalized mem x f st d j ops tag h bs t u n where
  empty : tag = .stopped → bs = [] → ∃ s lo hi, Done.Bus.Stopped mem x f st d j h t u n s lo hi
  more : tag = .stopped → bs ≠ [] → ∃ s lo hi, Done.Bus.Search mem x f st d j h bs t u n s lo hi

/-- Chosen before any status tape, suffix, or schedule. The external
history changes neither the selected accounts nor their charged work. -/
abbrev ServicedStream (mem : BootByteWalk.Bytes) (x : XSt) : Prop :=
  ∀ {hdr initial h m xs u n}, start? hdr initial = some (h,m) → Approved h h.start m xs u n →
    ∃ bs t, Verified h m xs u n bs t ∧
      ∀ f st tail (limit : Nat), 16*limit < 2^64 →
        ∃ j ops tag, Raw.Receipt mem x f st (offered t.input tail) limit j ops tag ∧
          Raw.Samples st limit j ops tag ∧ Observed mem x f st j ops tag h bs t m n ∧
          Serviced mem x f st (offered t.input tail) j ops tag h bs t u n ∧
          (st = (fun _ => 0x21) → xs.length < limit →
            j = t.input.length + t.output.length ∧ ops = Traffic.schedule h bs ∧ tag = .stopped)

theorem execute_interleaved (mem : BootByteWalk.Bytes) (cpu : XSt) (plan : ServicePilotProbeBoot.Plan) :
    ∃ x, Startup.Run mem cpu plan x ∧ Nonce.Shared.Contract mem x ∧
      Enroll.Fabric.Contract mem x ∧ Done.Bus.Contract mem x ∧
      (∀ f st d limit, 16*limit < 2^64 → ∃ j ops tag,
        Raw.Receipt mem x f st d limit j ops tag ∧ Done.Linked mem x st d j ops tag) ∧
      ServicedStream mem x := by
  obtain ⟨x,boot,bus,header,raw,stream⟩ := execute_done mem cpu plan
  refine ⟨x,boot,bus,header,Done.Bus.contract boot,raw,?_⟩
  intro hdr initial h m xs u n start ok
  obtain ⟨bs,t,v,go⟩ := stream start ok
  refine ⟨bs,t,v,?_⟩
  intro f st tail limit fit
  obtain ⟨j,ops,tag,r,samples,obs,a,ready⟩ := go f st tail limit fit
  refine ⟨j,ops,tag,r,samples,obs,⟨a,?_,?_⟩,ready⟩
  · rintro rfl rfl
    obtain ⟨s,lo,hi,p⟩ := a.stop rfl rfl
    exact ⟨s,lo,hi,Done.Bus.stopped boot p⟩
  · rintro rfl more
    exact Done.Bus.search boot a.toMasked v more (Enroll.whole v.run r obs).2

#print axioms Serviced
#print axioms execute_interleaved
end FormLang.Architecture.ServiceResident.Grant
