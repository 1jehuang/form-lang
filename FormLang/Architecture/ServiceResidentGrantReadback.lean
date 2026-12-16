import FormLang.Architecture.ServiceResidentGrantClosing
import FormLang.Architecture.ServiceResidentGrantReadOnly
import FormLang.Architecture.ServiceResidentGrantStop
import FormLang.Architecture.ServiceResidentScrub

/-! Use the original pre-wipe readback, not a replay or a permission to
substitute a new bank. The durable writer may have paid for work the guest
has not started, including the rest of a partially transmitted batch. -/
namespace FormLang.Architecture.ServiceResident.Grant
open Sys.KResident
open Sys.KServiceRecovery (Job price)

open Backend.X64 ServiceResidentWitnessElf
open ServiceResidentWitnessElf.Traffic (Op)
open ServicePilotWirePoll (Status)

/-- Every occupied row can be compared with a separately supplied history.
There is no inference of a real durable store from guest state alone. -/
def Compared (h : Header) (bs : List Batch) (es : List Entry) (w : XSt) (tag : Raw.Tag) : Prop :=
  ∀ {i a xs z}, i < 16 → Lane h bs i a xs z →
    let row := Admission.account Admission.bankLayout w i
    row.epoch = a.account.epoch + (owned i es).length ∧
    row.epoch ≤ z.account.epoch ∧ z.account.fuel ≤ row.fuel ∧
    (tag = .stopped → (∀ j t, Rate.Record.paid j t false ∉ xs) →
      (xs.filterMap granted).map Job.f =
        ((bs.flatMap Batch.submitted).filter fun f => i == f.owner) → row = z.account)

variable {input output : Bytes} {h : Header} {bs : List Batch} {es : List Entry} {u : State}
  {mem : BootByteWalk.Bytes} {x w : XSt} {f : Controller.Inputs} {status : Status}
  {j : Nat} {ops : List Op} {tag : Raw.Tag} {limit : Nat}

theorem compare_rows (s : Session input output h bs es u)
    (r : Raw.Result mem x f status limit j ops tag)
    (cut : ∃ tail, input = Traffic.stream false ops ++ tail)
    (bank : Charge.Readback h (Charge.ledger (Traffic.stream false ops)) w) :
    Compared h bs (Charge.ledger (Traffic.stream false ops)) w tag := by
  intro i a xs z lt l
  obtain ⟨fuel,epoch⟩ := bank.rows i lt
  rw [← l.start] at fuel epoch
  obtain ⟨number,top,low⟩ := (l.prefix_at s cut).rows fuel epoch
  refine ⟨number,top,low,?_⟩
  rintro rfl none all
  rw [(whole_rx s r cut).2.2] at fuel epoch
  exact exact_rows l.steps none (l.matched s all) fuel epoch

/-- Preserve the endpoint and all original cleanup guarantees, now naming
the planned header at the same byte cut. No bank is promised before READY. -/
def EndAt (post : Cleanup.Post) (mem : BootByteWalk.Bytes) (x : XSt) (f : Controller.Inputs)
    (status : Status) (j : Nat) (ops : List Op) (tag : Raw.Tag) (h : Header) (bs : List Batch) : Prop :=
  let rx := Traffic.stream false ops
  let es := Charge.ledger rx
  (tag = .rejected ∧ Raw.Head x status j ops ∧ es = [] ∧
    ∃ w, Abort.Rejected x w ∧ post w 0x1003da false 20523) ∨
  ∃ tail v w, readHeader rx = some (h,tail) ∧ Charge.At mem x f h es v ∧
    Charge.Endpoint mem x status j ops v w tag ∧ Charge.Readback h es w ∧
    Compared h bs es w tag ∧ Cleanup.FinishFor post mem w tag ∧
    ∀ e ∈ es, Cleanup.TimedFor post mem f h.nonce e

theorem readback {post} (s : Session input output h bs es u)
    (r : Raw.Result mem x f status limit j ops tag)
    (cut : ∃ tail, input = Traffic.stream false ops ++ tail)
    (b : Cleanup.ConfirmedFor post mem x f status j ops tag) :
    EndAt post mem x f status j ops tag h bs := by
  rcases b with early | ⟨_,tail,v,w,read,path,last,bank,done,time⟩
  · exact .inl early
  · obtain rfl := recognized s cut read
    exact .inr ⟨tail,v,w,read,path,last,bank,compare_rows s r cut bank,done,time⟩

#print axioms compare_rows
#print axioms readback
end FormLang.Architecture.ServiceResident.Grant
