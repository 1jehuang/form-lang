import FormLang.Architecture.ServiceResidentChargeReceipt
import FormLang.Architecture.ServiceResidentChargePrice
import FormLang.Architecture.ServiceResidentChargeRows
import FormLang.Architecture.ServiceResidentChargeTicket
import FormLang.Architecture.ServiceResidentChargeHorizon

/-! Guest debits follow the bytes actually received, not transport success.
The live account projection just before wipe includes the last issued
record. No credit is inferred for a later row never reached. This is not
a commitment to deliver a reply, authenticate a tenant or persist a debit. -/
namespace FormLang.Architecture.ServiceResident.Charge
open Backend.X64 Sys.KResident ServiceResidentWitnessElf
open ServiceResidentWitnessElf.Traffic (Op Walk)
open ServicePilotWirePoll (Status)
open Sys.KReady.Progress (Round)

variable {ram : BootByteWalk.Bytes} {x y v : XSt} {f : Controller.Inputs} {h : Header}
  {input output : Bytes} {bs : List Batch} {rs : List Round} {es pre post : List Entry}
  {s : State} {k : Nat} {b : Batch} {e : Entry} {status : Status} {i j : Nat} {xs : List Op}
variable {raw wire bad : Bytes} {front ops : List Op} {d : Nat → UInt8} {pass : Bool}

open ServiceResidentCalls (work)
open ServicePilotRecurring (counter)

/-- Read back sequence, nonce, work and all sixteen balances from the same
endpoint, after RET when one occurred and always before terminal erasure. -/
structure Readback (h : Header) (es : List Entry) (w : XSt) : Prop where
  sequence : w.m.mem 0x11b400 = es.length
  nonce : w.m.mem 0x11b408 = h.nonce
  invoked : counter w = (es.filterMap work).length
  rows : ∀ i, i < 16 →
    let row := Admission.account Admission.bankLayout w i
    row.fuel + ((owned i es).map Entry.charge).sum = (bank h.accounts i).fuel ∧
    row.epoch = (bank h.accounts i).epoch +
      ((owned i es).map fun t => Sys.KServiceLedger.tickets t.response).sum
  subtotal : let k := (es.map billed).sum
    k = ((List.range 16).map fun i => (charges i es).sum).sum ∧
    4163*counter w ≤ k ∧ k ≤ 4164*counter w + 50*(es.map Entry.charge).sum ∧ k ≤ 16960*counter w

variable {limit : Nat} {tag : Raw.Tag} {w : XSt}

theorem Snapshot.readback (snap : Snapshot ram x h es v) (same : Same v w) : Readback h es w := by
  obtain ⟨seq,nonce,count⟩ := snap.numbered
  refine ⟨(same.bank _ (by decide) (by decide)).trans seq,
    (same.bank _ (by decide) (by decide)).trans nonce,same.count.trans count,?_,?_⟩
  · intro i hi
    rw [same.rows i hi]; exact snap.rows i hi
  · rw [same.count]; exact snap.price_exact

/-- Every accepted non-rejection consumes its epoch, including cancellation.
The final echo and any response bytes may be missing. -/
theorem Snapshot.spent {q} (snap : Snapshot ram x h es v) (same : Same v w)
    (atEntry : es = pre ++ e::post) (eq : e.frame.decode = some q) (ok : e.response ≠ .rejected) :
    q.epoch < (Admission.account Admission.bankLayout w q.owner).epoch := by
  subst es
  have hi := (snap.channels e (List.mem_append_right _ (by simp))).1
  rw [← (Sys.KServiceSession.Frame.bounds eq).1] at hi
  obtain ⟨_,_,tr,live⟩ := snap.state
  rw [same.rows q.owner hi,live.held q.owner hi]
  exact Charge.spent tr eq ok

/-- Startup refusal has no entries. Otherwise the same issued ledger is
both an actual service cut and the balance at the observed endpoint. -/
def Statement (ram : BootByteWalk.Bytes) (x : XSt) (f : Controller.Inputs)
    (status : Status) (j : Nat) (xs : List Op) (tag : Raw.Tag) : Prop :=
  let rx := Traffic.stream false xs
  (tag = .rejected ∧ Raw.Head x status j xs ∧ ledger rx = [] ∧ ∃ w, Abort.Rejected x w) ∨
  ∃ h tail v w, readHeader rx = some (h,tail) ∧ At ram x f h (ledger rx) v ∧
    Endpoint ram x status j xs v w tag ∧ Readback h (ledger rx) w

theorem statement (r : Raw.Receipt ram x f status d limit j xs tag) :
    Statement ram x f status j xs tag := by
  rcases account r with reject | ⟨_,_,_,_,dec,path,finish⟩
  · exact Or.inl reject
  · exact Or.inr ⟨_,_,_,_,dec,path,finish,path.snapshot.readback finish.bank⟩

theorem execute (ram : BootByteWalk.Bytes) (initial : XSt) (plan : ServicePilotProbeBoot.Plan) :
    ∃ x, Startup.Run ram initial plan x ∧ Raw.Guards (Traffic.read resident) ∧
      ∀ f status d (limit : Nat), 16*limit < 2^64 →
        ∃ j xs tag, Raw.Receipt ram x f status d limit j xs tag ∧ Raw.Samples status limit j xs tag ∧
          Statement ram x f status j xs tag ∧
          ∀ {other y g k ys q}, Raw.Receipt other y g status d limit k ys q →
            j = k ∧ xs = ys ∧ tag = q := by
  obtain ⟨x,boot,sites,run⟩ := Raw.execute ram initial plan
  refine ⟨x,boot,sites,?_⟩
  intro f status d limit fits
  obtain ⟨j,xs,tag,r,timed,unique⟩ := run f status d limit fits
  exact ⟨j,xs,tag,r,timed,statement r,unique⟩

#print axioms Snapshot.readback
#print axioms Snapshot.spent
#print axioms statement
#print axioms execute
end FormLang.Architecture.ServiceResident.Charge
