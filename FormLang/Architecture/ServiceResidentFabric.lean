import FormLang.Architecture.ServiceResidentEnroll
import FormLang.Architecture.ServiceResidentFabricPaid

/-! Checked offers with an actual interleaving from CALL to first batch
or refusal. After enrollment we use the projected loop. This does not
assert whole-guest instruction coverage or concurrent physical I/O. -/
namespace FormLang.Architecture.ServiceResident.Grant
open Backend.X64 Sys.KResident Sys.KResident.Review ServiceResidentWitnessElf
open ServicePilotWirePoll (Status)

/-- A later timeout does not erase a successful header. On a stopped
receipt, the charged continuation is available for every device history
at the exact clock, not just the history with no external events. -/
structure Scheduled (mem : BootByteWalk.Bytes) (x : XSt) (f : Controller.Inputs)
    (st d : Status) (j : Nat) (ops : List Traffic.Op) (tag : Raw.Tag)
    (h : Header) (bs : List Batch) (t : Stream.Trace) (u : State) (n : Book) : Prop extends
    Enrolled mem x f st d j ops tag h bs t u n where
  selected : (∃ k z, Enroll.Failure x st d j ops tag k z) ∨
    ∃ v rest, Enroll.Started mem x st d h v ∧ v.reads ≤ j ∧
      ops = Traffic.startup h ++ rest ∧ Traffic.Walk st 0 (Traffic.startup h) v.reads true (Traffic.startup h)
  mixed : tag = .stopped → ∃ v, Enroll.Fabric.Paid mem x f st d j h bs t u n v ∧ v.reads ≤ j ∧
    Traffic.Walk st v.reads (Traffic.rounds h h.start bs) j true (Traffic.rounds h h.start bs)

theorem scheduled {mem cpu plan x f st tail limit j ops tag h m xs u n bs t}
    (boot : Startup.Run mem cpu plan x) (verified : Verified h m xs u n bs t)
    (r : Raw.Receipt mem x f st (offered t.input tail) limit j ops tag)
    (obs : Observed mem x f st j ops tag h bs t m n) :
    Scheduled mem x f st (offered t.input tail) j ops tag h bs t u n := by
  have e := enrolled boot verified r obs
  refine ⟨e,Enroll.offered verified e.header,?_⟩
  rintro rfl
  obtain ⟨_,v,_,_,_,a,le,suffix,_⟩ := e.finish rfl
  exact ⟨v,Enroll.Fabric.paid boot a verified f (Enroll.whole verified.run r obs).2,le,suffix⟩

/-- Chosen before any status tape, suffix, or schedule. The external
history changes neither the selected accounts nor their charged work. -/
abbrev ScheduledStream (mem : BootByteWalk.Bytes) (x : XSt) : Prop :=
  ∀ {hdr initial h m xs u n}, start? hdr initial = some (h,m) → Approved h h.start m xs u n →
    ∃ bs t, Verified h m xs u n bs t ∧
      ∀ f st tail (limit : Nat), 16*limit < 2^64 →
        ∃ j ops tag, Raw.Receipt mem x f st (offered t.input tail) limit j ops tag ∧
          Raw.Samples st limit j ops tag ∧ Observed mem x f st j ops tag h bs t m n ∧
          Scheduled mem x f st (offered t.input tail) j ops tag h bs t u n ∧
          (st = (fun _ => 0x21) → xs.length < limit →
            j = t.input.length + t.output.length ∧ ops = Traffic.schedule h bs ∧ tag = .stopped)

theorem execute_fabric (mem : BootByteWalk.Bytes) (cpu : XSt) (plan : ServicePilotProbeBoot.Plan) :
    ∃ x, Startup.Run mem cpu plan x ∧ Nonce.Shared.Contract mem x ∧
      Enroll.Fabric.Contract mem x ∧ ScheduledStream mem x := by
  obtain ⟨x,boot,stream,bus⟩ := execute_shared mem cpu plan
  refine ⟨x,boot,bus,Enroll.Fabric.contract boot,?_⟩
  intro hdr initial h m xs u n start ok
  obtain ⟨bs,t,v,go⟩ := stream start ok
  refine ⟨bs,t,v,?_⟩
  intro f st tail limit fit
  obtain ⟨j,ops,tag,r,samples,obs,ready⟩ := go f st tail limit fit
  exact ⟨j,ops,tag,r,samples,obs,scheduled boot v r obs,ready⟩

#print axioms scheduled
#print axioms execute_fabric
end FormLang.Architecture.ServiceResident.Grant
