import FormLang.Architecture.ServiceResidentReviewPlan
import FormLang.Architecture.ServiceResidentReviewReady
import FormLang.Architecture.ServiceResidentShared

/-! One projected boot, checked stream and charged guest prefix. Checks of
supplied snapshots cannot authenticate a principal, a clock or storage.
The explicit offered tape is a forecast including STOP, not an I/O proof. -/
namespace FormLang.Architecture.ServiceResident.Grant
open Sys.KResident Sys.KResident.Review Backend.X64 ServiceResidentWitnessElf
open ServiceResidentWitnessElf.Traffic (Op)
open ServicePilotWirePoll (Status)

structure Observed (mem : BootByteWalk.Bytes) (x : XSt) (f : Controller.Inputs)
    (status : Status) (j : Nat) (ops : List Op) (tag : Raw.Tag)
    (h : Header) (bs : List Batch) (t : Stream.Trace) (m n : Book)
    : Prop extends Accounted mem x f status j ops tag h bs t where
  lanes : ∀ i, ∃ log, AllPaid log ∧ Rate.Trace i (view m i) log (view n i) ∧
    Posting i (view m i) log (view n i) (Charge.ledger (Traffic.stream false ops))
  matched : tag = .stopped → ∃ v w,
    Charge.At mem x f h (Charge.ledger (Traffic.stream false ops)) v ∧
    Charge.Endpoint mem x status j ops v w tag ∧
    (∀ i, i < 16 → Admission.account Admission.bankLayout w i = (view n i).account) ∧
    Cleanup.FinishFor ServiceResidentBus.Certified mem w tag

/-- Partial reads can leave approved work unissued. Only an actual completed
stop makes every one of the 16 pre-wipe epoch and fuel rows exact. -/
theorem reviewed {mem x f status d limit j ops tag h m xs u n bs t}
    (v : Verified h m xs u n bs t) (r : Raw.Receipt mem x f status d limit j ops tag)
    (live : Cleanup.ConfirmedFor ServiceResidentBus.Certified mem x f status j ops tag)
    (agree : Agrees d t.input ops) : Observed mem x f status j ops tag h bs t m n := by
  have s : Session t.input t.output h bs t.entries t.after := by rw [v.after]; exact v.run
  have g := account (t := t) s r live agree
  refine ⟨g,?_,?_⟩
  · intro i
    obtain ⟨log,l,a,_⟩ := v.paid i
    exact ⟨log,a,l.steps,g.posted l⟩
  intro stopped
  rcases g.outcome with early | ⟨_,y,w,_,atY,last,_,comp,finish,_⟩
  · have bad := early.1.symm.trans stopped
    contradiction
  refine ⟨y,w,atY,last,?_,finish⟩
  intro i hi
  obtain ⟨_,l,a,frames⟩ := v.paid i
  exact (comp hi l).2.2.2 stopped a.no_loss frames

abbrev CheckedStream (mem : BootByteWalk.Bytes) (x : XSt) : Prop :=
  ∀ {hdr initial h m xs u n}, start? hdr initial = some (h,m) → Approved h h.start m xs u n →
    ∃ bs t, Verified h m xs u n bs t ∧
      ∀ inputs status tail (limit : Nat), 16*limit < 2^64 →
        ∃ j ops tag, Raw.Receipt mem x inputs status (offered t.input tail) limit j ops tag ∧
          Raw.Samples status limit j ops tag ∧ Observed mem x inputs status j ops tag h bs t m n ∧
          (status = (fun _ => 0x21) → xs.length < limit →
            j = t.input.length + t.output.length ∧ ops = Traffic.schedule h bs ∧ tag = .stopped)

/-- Arbitrary approved prefixes, including the empty one. A sufficient turn
horizon and a first-ready UART give a concrete completion of this same run.
All other status streams retain the prefix, sample and cleanup guarantees. -/
theorem execute_input (mem : BootByteWalk.Bytes) (initialCPU : XSt) (plan : ServicePilotProbeBoot.Plan) :
    ∃ x, Startup.Run mem initialCPU plan x ∧ Prime.Setup x (Prime.finish (Prime.start x)) ∧
      Raw.Guards (Traffic.read resident) ∧ CheckedStream mem x ∧
      (∀ f st d limit, 16*limit < 2^64 → ∃ j xs tag, Raw.Receipt mem x f st d limit j xs tag) ∧
      ∀ {f st d limit j xs tag}, Raw.Receipt mem x f st d limit j xs tag →
        Nonce.Linked x (Prime.finish (Prime.start x)) st d j xs tag := by
  obtain ⟨x,boot,guards,go⟩ := ServiceResidentBus.execute mem initialCPU plan
  have set := Prime.setup boot
  refine ⟨x,boot,set,guards,?_,?_,fun r => Nonce.linked boot set r⟩
  case refine_2 =>
    intro f st d limit fits
    obtain ⟨j,xs,tag,r,_⟩ := go f st d limit fits
    exact ⟨j,xs,tag,r⟩
  intro hdr initial h m xs u n start ok
  obtain ⟨bs,t,v⟩ := verify start ok
  refine ⟨bs,t,v,?_⟩
  intro inputs status tail limit fits
  obtain ⟨j,ops,tag,r,samples,live,unique⟩ := go inputs status (offered t.input tail) limit fits
  refine ⟨j,ops,tag,r,samples,reviewed v r live (offered_agrees _ _ _),?_⟩
  intro first lt
  subst status
  have size : xs.length = bs.length := by simpa using congrArg List.length v.order
  rw [size] at lt
  exact unique (ready_receipt boot.armed v.run lt inputs tail)

/-- Schedule the actual CALL, scheduler setup, TX, nonce RX, and refusal
cleanup with checked DMA and page walks between arbitrary instructions. -/
theorem execute_shared (mem : BootByteWalk.Bytes) (initialCPU : XSt) (plan : ServicePilotProbeBoot.Plan) :
    ∃ x, Startup.Run mem initialCPU plan x ∧ CheckedStream mem x ∧ Nonce.Shared.Contract mem x := by
  obtain ⟨x,boot,set,_,stream,go,linked⟩ := execute_input mem initialCPU plan
  refine ⟨x,boot,stream,Nonce.Shared.contract boot set ?_⟩
  intro st d
  -- A zero-turn receipt never invokes a scheduled device.
  obtain ⟨j,xs,tag,r⟩ := go (fun _ => ⟨plan.scratch, plan.flags, fun _ => .quiet⟩) st d 0 (by decide)
  exact ⟨j,xs,tag,linked r⟩

/-- The same boot gives an isolated byte image for every controller cut,
not only successful requests. The bound ends at the first nonce handoff
or refusal OUT and says nothing about how long the next input may wait. -/
theorem execute_prefix (mem : BootByteWalk.Bytes) (initialCPU : XSt) (plan : ServicePilotProbeBoot.Plan) :
    ∃ x, Startup.Run mem initialCPU plan x ∧ CheckedStream mem x ∧
      (∀ st d ie, ∃ n v, Nonce.Timeline x ie st d n v ∧ 1632 ≤ n ∧ n ≤ 120022037) ∧
      ∀ {ie st d k v}, Nonce.launch x ie st d k = some v → Nonce.Frame mem x ie st d v := by
  obtain ⟨x,boot,stream,mixed⟩ := execute_shared mem initialCPU plan
  refine ⟨x,boot,stream,?_,fun path => Nonce.frame boot path⟩
  intro st d ie
  obtain ⟨n,v,h,lo,hi⟩ := mixed.ticksToStop st d ie
  exact ⟨n,v,h.trace,lo,hi⟩

/-- Forget RX execution, retaining the old greeting interface. -/
theorem execute_serial (mem : BootByteWalk.Bytes) (initialCPU : XSt) (plan : ServicePilotProbeBoot.Plan) :
    ∃ x, Startup.Run mem initialCPU plan x ∧ Prime.Setup x (Prime.finish (Prime.start x)) ∧
      Raw.Guards (Traffic.read resident) ∧ CheckedStream mem x ∧
      (∀ f st d limit, 16*limit < 2^64 → ∃ j xs tag, Raw.Receipt mem x f st d limit j xs tag) ∧
      ∀ {f st d limit j xs tag}, Raw.Receipt mem x f st d limit j xs tag →
        Hello.Linked x (Prime.finish (Prime.start x)) st j xs tag := by
  obtain ⟨x,boot,set,guards,go,any,_⟩ := execute_input mem initialCPU plan
  exact ⟨x,boot,set,guards,go,any,fun r => Hello.linked boot set r⟩

theorem execute_linked (mem : BootByteWalk.Bytes) (initialCPU : XSt) (plan : ServicePilotProbeBoot.Plan) :
    ∃ x, Startup.Run mem initialCPU plan x ∧ Prime.Setup x (Prime.finish (Prime.start x)) ∧
      Raw.Guards (Traffic.read resident) ∧ CheckedStream mem x := by
  obtain ⟨x,boot,set,guards,go,_⟩ := execute_serial mem initialCPU plan
  exact ⟨x,boot,set,guards,go⟩

/-- The original checked grant contract, forgetting only the linked setup evidence. -/
theorem execute_checked (mem : BootByteWalk.Bytes) (initialCPU : XSt) (plan : ServicePilotProbeBoot.Plan) :
    ∃ x, Startup.Run mem initialCPU plan x ∧ Raw.Guards (Traffic.read resident) ∧ CheckedStream mem x := by
  obtain ⟨x,boot,_,guards,go⟩ := execute_linked mem initialCPU plan
  exact ⟨x,boot,guards,go⟩

#print axioms reviewed
#print axioms execute_input
#print axioms execute_shared
#print axioms execute_prefix
#print axioms execute_serial
#print axioms execute_linked
#print axioms execute_checked
end FormLang.Architecture.ServiceResident.Grant
