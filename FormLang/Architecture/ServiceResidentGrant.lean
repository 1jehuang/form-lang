import FormLang.Architecture.ServiceResidentGrantReadback
import FormLang.Architecture.ServiceResidentGrantWatch
import FormLang.Architecture.ServiceResidentGrantTape
import FormLang.Architecture.ServiceResidentBus

/-! Conditional end-to-end durable grant accounting under the projected RX model.
Storage authentication, faithful time and physical execution are not derived. -/
namespace FormLang.Architecture.ServiceResident.Grant
open Sys.KResident
open Sys.KServiceRecovery (Job price)

open Backend.X64 ServiceResidentWitnessElf
open ServiceResidentWitnessElf.Traffic (Op)
open ServicePilotWirePoll (Status)

/-- Authorizations can exceed the issued entries if the VM never receives
a complete turn or does not reach an owner. -/
structure Accounted (mem : BootByteWalk.Bytes) (x : XSt) (f : Controller.Inputs)
    (status : Status) (j : Nat) (xs : List Op) (tag : Raw.Tag)
    (h : Header) (bs : List Batch) (t : Stream.Trace) : Prop where
  order : ∃ tail, Traffic.schedule h bs = xs ++ tail
  rx : ∃ tail, t.input = Traffic.stream false xs ++ tail
  tx : ∃ tail, t.output = Traffic.stream true xs ++ tail
  issued : ∃ more, t.entries = Charge.ledger (Traffic.stream false xs) ++ more
  posted : ∀ {i a log z}, Lane h bs i a log z →
    Posting i a log z (Charge.ledger (Traffic.stream false xs))
  outcome : EndAt ServiceResidentBus.Certified mem x f status j xs tag h bs
  done : tag = .stopped →
    Traffic.stream false xs = t.input ∧ Traffic.stream true xs = t.output ∧
    Charge.ledger (Traffic.stream false xs) = t.entries

theorem account {mem x f status d limit j xs tag h bs} {t : Stream.Trace}
    (s : Session t.input t.output h bs t.entries t.after)
    (r : Raw.Receipt mem x f status d limit j xs tag)
    (live : Cleanup.ConfirmedFor ServiceResidentBus.Certified mem x f status j xs tag)
    (same : Agrees d t.input xs) : Accounted mem x f status j xs tag h bs t := by
  have cut := Grant.trace s r same
  obtain ⟨rx,tx⟩ := directions s cut
  refine ⟨cut,rx,tx,Grant.prefix s rx,fun l => l.prefix_at s rx,
    readback s r.result rx live,?_⟩
  rintro rfl
  exact whole_rx s r.result rx

/-- Construct the predicted input entirely from static offers. The actual
header, partial packets, failures and waits use one boot and one receipt.
Only bytes common to the RX plan and completed reads have to agree.
No supply premise or bound on consumed length is required. -/
theorem execute (mem : BootByteWalk.Bytes) (initialCPU : XSt) (plan : ServicePilotProbeBoot.Plan) :
    ∃ x, Startup.Run mem initialCPU plan x ∧ Raw.Guards (Traffic.read resident) ∧
      ∀ inputs status d (limit : Nat), 16*limit < 2^64 →
        ∃ j xs tag, Raw.Receipt mem x inputs status d limit j xs tag ∧ Raw.Samples status limit j xs tag ∧
          Cleanup.ConfirmedFor ServiceResidentBus.Certified mem x inputs status j xs tag ∧
          (∀ {other y g k ys q}, Raw.Receipt other y g status d limit k ys q →
            j = k ∧ xs = ys ∧ tag = q) ∧
          ∀ {h bs}, Header.Valid h → Offers h 0 bs →
            ∃ t, Stream.predict? h.bytes (bs.map Batch.bytes) [0,0] = some t ∧
              (Agrees d t.input xs → Accounted mem x inputs status j xs tag h bs t) := by
  obtain ⟨x,boot,guards,go⟩ := ServiceResidentBus.execute mem initialCPU plan
  refine ⟨x,boot,guards,?_⟩
  intro inputs status d limit fits
  obtain ⟨j,xs,tag,r,samples,live,unique⟩ := go inputs status d limit fits
  refine ⟨j,xs,tag,r,samples,live,unique,?_⟩
  intro h bs valid offers
  obtain ⟨input,output,es,u,s⟩ := Offers.session valid offers
  refine ⟨⟨input,output,es,u⟩,Stream.predict?_iff.mpr ⟨h,bs,rfl,rfl,rfl,s⟩,?_⟩
  exact account (t := ⟨input,output,es,u⟩) s r live

#print axioms account
#print axioms execute
end FormLang.Architecture.ServiceResident.Grant
