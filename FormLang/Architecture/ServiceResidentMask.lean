import FormLang.Architecture.ServiceResidentMaskChecked
import FormLang.Architecture.ServiceResidentFabric

/-! The first live batch mask after a checked enrollment. IRQ supply
is distinct from UART readiness. The following loop remains projected. -/
namespace FormLang.Architecture.ServiceResident.Grant
open Backend.X64 Sys.KResident Sys.KResident.Review ServiceResidentWitnessElf
open ServicePilotWirePoll (Status)

/-- The same two poll positions work for every interleaving through READY.
The actual post-interleaving memory, not a restarted machine, feeds the mask. -/
structure Masked (mem : BootByteWalk.Bytes) (x : XSt) (f : Controller.Inputs)
    (st d : Status) (j : Nat) (ops : List Traffic.Op) (tag : Raw.Tag)
    (h : Header) (bs : List Batch) (t : Stream.Trace) (u : State) (n : Book) : Prop extends
    Scheduled mem x f st d j ops tag h bs t u n where
  first : tag = .stopped → ∃ v lo hi, Enroll.Fabric.Paid mem x f st d j h bs t u n v ∧
    ∀ ie q, ServiceResidentBus.ticks q = Enroll.price v.reads h →
      let z := Nonce.Shared.traffic x q
      let r := Enroll.Fabric.overlay z.1 v
      Enroll.Fabric.execute x ie st d q = some (.header r,z.2) ∧
        Mask.Checked mem x f st d j h bs t u n r lo hi

theorem masked {mem cpu plan x f st tail limit j ops tag h m xs u n bs t}
    (boot : Startup.Run mem cpu plan x) (verified : Verified h m xs u n bs t)
    (r : Raw.Receipt mem x f st (offered t.input tail) limit j ops tag)
    (obs : Observed mem x f st j ops tag h bs t m n)
    (sched : Scheduled mem x f st (offered t.input tail) j ops tag h bs t u n) :
    Masked mem x f st (offered t.input tail) j ops tag h bs t u n := by
  refine ⟨sched,?_⟩
  rintro rfl
  obtain ⟨v,a,_,w⟩ := sched.mixed rfl
  let d := offered t.input tail
  obtain ⟨lo,hi,l,p,le,suffix⟩ := Mask.polls w (d v.rx) (d (v.rx+1))
  refine ⟨v,lo,hi,a,?_⟩
  intro ie q k z u'
  obtain ⟨run,installed,_⟩ := a.all ie q k
  exact ⟨run,Mask.checked (tail := tail) (Mask.entry boot run installed)
    verified f a.start.rx (Enroll.whole verified.run r obs).2 l p le suffix⟩

/-- Chosen before any status tape, suffix, or schedule. The external
history changes neither the selected accounts nor their charged work. -/
abbrev MaskedStream (mem : BootByteWalk.Bytes) (x : XSt) : Prop :=
  ∀ {hdr initial h m xs u n}, start? hdr initial = some (h,m) → Approved h h.start m xs u n →
    ∃ bs t, Verified h m xs u n bs t ∧
      ∀ f st tail (limit : Nat), 16*limit < 2^64 →
        ∃ j ops tag, Raw.Receipt mem x f st (offered t.input tail) limit j ops tag ∧
          Raw.Samples st limit j ops tag ∧ Observed mem x f st j ops tag h bs t m n ∧
          Masked mem x f st (offered t.input tail) j ops tag h bs t u n ∧
          (st = (fun _ => 0x21) → xs.length < limit →
            j = t.input.length + t.output.length ∧ ops = Traffic.schedule h bs ∧ tag = .stopped)

theorem execute_masked (mem : BootByteWalk.Bytes) (cpu : XSt) (plan : ServicePilotProbeBoot.Plan) :
    ∃ x, Startup.Run mem cpu plan x ∧ Nonce.Shared.Contract mem x ∧
      Enroll.Fabric.Contract mem x ∧ MaskedStream mem x := by
  obtain ⟨x,boot,bus,contract,stream⟩ := execute_fabric mem cpu plan
  refine ⟨x,boot,bus,contract,?_⟩
  intro hdr initial h m xs u n start ok
  obtain ⟨bs,t,v,go⟩ := stream start ok
  refine ⟨bs,t,v,?_⟩
  intro f st tail limit fit
  obtain ⟨j,ops,tag,r,samples,obs,sched,ready⟩ := go f st tail limit fit
  exact ⟨j,ops,tag,r,samples,obs,masked boot v r obs sched,ready⟩

#print axioms masked
#print axioms execute_masked
end FormLang.Architecture.ServiceResident.Grant
