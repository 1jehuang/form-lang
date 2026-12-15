import FormLang.Architecture.ServiceResidentProgress
import FormLang.Architecture.ServiceResidentBitPrice
import FormLang.Sys.KResidentIntakeAccount

/-!
# Structured workloads on the live resident service

The application boundary is the canonical decoded request, not a Python
parser proof. A Hamming job uses unequal bit positions as its specification,
not the guest program or its output. All jobs below refer to one extension
of the current machine, with unrelated submissions allowed in the same turn.
-/
namespace FormLang.Architecture.ServiceResident
open Backend.X64 Sys Sys.KResident ServiceResidentWitnessElf
open KService (Account Request Response)
open KServiceSession (Frame)
open Controller (Inputs Delivery publish)
open KReady.Progress (Round)
open ServiceResidentCalls (work)

inductive BitJob where
  | count (xs : List Bool) (small : xs.length < 256)
  | hamming (j : KDistance.Job)

namespace BitJob

def width : BitJob → Nat
  | .count xs _ => xs.length
  | .hamming j => 8 * j.left.length

def answer : BitJob → Nat
  | .count xs _ => xs.count true
  | .hamming j => KDistance.distance j

def request (i epoch : Nat) : BitJob → Request
  | .count xs _ => KBitset.request i epoch xs
  | .hamming j => KDistance.request i epoch j

def frame (i epoch : Nat) (job : BitJob) : Frame :=
  ⟨i,KService.Wire.encode (request i epoch job)⟩

theorem bounds (job : BitJob) : job.answer ≤ job.width ∧ job.width < 256 := by
  cases job with
  | count _ small => exact ⟨List.count_le_length,small⟩
  | hamming j =>
    simp only [answer,width,← KDistance.mismatches,← KDistance.cost]
    exact ⟨List.count_le_length, by rw [KDistance.cost]; have := j.bound; omega⟩

private theorem spec (job : BitJob) (i epoch : Nat) :
    let q := request i epoch job
    q.owner = i ∧ q.epoch = epoch ∧ q.cancel = false ∧ q.code.length = job.width ∧
    KInvoke.engine q.input q.code = some (UInt8.ofNat job.answer) ∧
    price q = bitPrice job.width job.answer := by
  cases job with
  | count xs fit =>
    exact ⟨rfl,rfl,rfl,by simp [request,KBitset.request,KBitset.encode,width],
      KBitset.exact_count xs fit,bit_price i epoch xs fit⟩
  | hamming j =>
    exact ⟨rfl,rfl,rfl,by simp [request,KDistance.request,KBitset.request,KBitset.encode,
      width,KDistance.cost],KDistance.exact_distance j,distance_price i epoch j⟩

theorem decoded (job : BitJob) (i epoch : Nat) (fits : epoch < 2^64) :
    (job.frame i epoch).decode = some (job.request i epoch) := by
  obtain ⟨own,eq,_,size,_⟩ := job.spec i epoch
  exact KService.Wire.decode_iff.mpr ⟨own,⟨by rw [eq]; exact fits,
    by rw [size]; exact Nat.le_of_lt job.bounds.2⟩,rfl⟩

/-- Guest eligibility, after external identity, rate and reservation checks.
The wire itself can also contain refused frames. -/
def eligible (a : Account) (epoch : Nat) (job : BitJob) :=
  epoch = a.epoch ∧ a.epoch < 2^64 - 1 ∧ job.width ≤ a.fuel

theorem service (job : BitJob) (a : Account) (i epoch : Nat) :
    let out := KService.dispatch KInvoke.engine a (job.request i epoch)
    (job.eligible a epoch → out = (.result (UInt8.ofNat job.answer),⟨epoch+1,a.fuel-job.width⟩)) ∧
    (¬job.eligible a epoch → out = (.rejected,a)) := by
  obtain ⟨_,eq,cancel,size,engine,_⟩ := job.spec i epoch
  simp only [KService.dispatch,eq,cancel,size,engine,eligible]
  have := job.bounds.2
  constructor
  · rintro ⟨rfl,fresh,fuel⟩
    rw [ite_eq_right (by omega),ite_eq_right (by decide),ite_eq_right (by omega)]
    rfl
  · intro denied
    split
    · rfl
    · rw [ite_eq_right (by decide),ite_eq_left (by omega)]

end BitJob

variable {ram : BootByteWalk.Bytes} {f : Inputs} {x y z : XSt} {h : Header}
  {e : Entry} {es : List Entry} {bs : List Batch} {rs : List Round}
  {u : State} {b : Batch} {k : Nat} {input output : Bytes}

/-- The balances here are read from the controller's actual intake,
publication and NEXT memories. A refusal costs no *service* instructions,
not zero scheduler or transport work. -/
structure Fulfilled (ram : BootByteWalk.Bytes) (f : Inputs) (nonce : Nat) (y v z : XSt)
    (e : Entry) (i epoch : Nat) (job : BitJob) : Prop where
  frame : e.frame = job.frame i epoch
  now : Admission.account Admission.bankLayout (publish v i) i = e.post
  after : Admission.account Admission.bankLayout z i = e.post
  exact : ∃ n s t fs src,
    Delivery ram f nonce n s t fs src e v (billed e) ∧
    Controller.Sanitized ram e fs (publish v i) ∧
    let a := Admission.account Admission.bankLayout y i
    (job.eligible a epoch →
      e.response = .result (UInt8.ofNat job.answer) ∧ (UInt8.ofNat job.answer).toNat = job.answer ∧
      e.post = ⟨epoch+1,a.fuel-job.width⟩ ∧ billed e = bitPrice job.width job.answer ∧
      PaidCut ram (f (e.number-1)) nonce s t src e (job.request i epoch) v (billed e)) ∧
    (¬job.eligible a epoch → e.response = .rejected ∧ e.post = a ∧ work e = none ∧
      billed e = 0 ∧ v = Admission.issue src i)

private theorem fulfilled {i epoch j : Nat} {job : BitJob} {v : XSt}
    (ok : Batch.Valid h u b) (mem : e ∈ (play u b).entries)
    (before : Admission.Holds (bank u.accounts) y)
    (after : Admission.Holds (bank (play u b).after.accounts) z)
    (pub : Publication ram f h.nonce y (play u b).entries (Traffic.turn h u b) j e v)
    (frame : e.frame = job.frame i epoch) (fits : epoch < 2^64) :
    Fulfilled ram f h.nonce y v z e i epoch job := by
  have own : e.frame.owner = i := by rw [frame]; rfl
  have hi : i < 16 := by
    have row := ok.permutation.mem_iff.mp (List.mem_map_of_mem mem)
    have index : i ∈ owners b.mask := by
      rw [← ok.ids,← own]
      simpa only [Batch.submitted,List.map_map,Function.comp_def] using
        (List.mem_map_of_mem (f := Frame.owner) row)
    exact List.mem_range.mp (List.mem_filter.mp index).1
  have dec : e.frame.decode = some (job.request i epoch) := by
    rw [frame]; exact job.decoded i epoch fits
  obtain ⟨n,s,t,fs,src,_,_,_,_,d,_,clean,_⟩ := pub.sanitized
  obtain ⟨out,last⟩ := ok.account mem dec
  obtain ⟨owner,_,_,_,_,cost⟩ := job.spec i epoch
  rw [owner] at out last
  have now := (d.output.bank _ (show e.frame.owner < 16 by rwa [own])).trans d.balance.symm
  rw [own] at now clean
  refine ⟨frame,now,(after i hi).trans last,n,s,t,fs,src,d,clean,?_⟩
  dsimp only
  rw [before i hi]
  have law := job.service (bank u.accounts i) i epoch
  constructor
  · intro paid
    obtain ⟨r,post⟩ := Prod.mk.inj (out.trans (law.1 paid))
    have call : work e = some (job.request i epoch) := by
      simp [work,r,ServiceResidentCalls.ran,dec]
    have bound := Nat.lt_of_le_of_lt job.bounds.1 job.bounds.2
    exact ⟨r,UInt8.toNat_ofNat'.trans (Nat.mod_eq_of_lt bound),post,
      by simp [billed,call,cost],paid_cut d (by rwa [own]) call⟩
  · intro denied
    obtain ⟨r,post⟩ := Prod.mk.inj (out.trans (law.2 denied))
    have skip : work e = none := by simp [work,r,ServiceResidentCalls.ran]
    have denied := d.skipped skip
    rw [own] at denied
    exact ⟨r,post,skip,denied.2.1,denied.1⟩

/-- One continuing machine serves *every* canonical bit count and Hamming
request offered in this batch. Neither the responses, the intervening peer
jobs, a common nonce across boots, nor any future batch is a premise. -/
theorem Online.workloads (p : Online ram x f h input output bs rs es u y k)
    (ok : Batch.Valid h u b) :
    ∃ r z j, Controller.TurnRun ram f h u y b r z j ∧
      Online ram x f h (input ++ (b.bytes ++ (play u b).acks h.nonce))
        (output ++ (play u b).bytes h.nonce) (bs ++ [b]) (rs ++ [r])
        (es ++ (play u b).entries) (play u b).after z (k+j) ∧
      Vacant ram z ∧ Scheduler.cost r.calls + j ≤ 272246 ∧ Traffic.batchCost b ≤ 5166 ∧
      ∀ (i epoch : Nat) (job : BitJob), epoch < 2^64 → job.frame i epoch ∈ b.submitted →
        ∃ e ∈ (play u b).entries, u.count < e.number ∧ e.number ≤ u.count + 16 ∧
          ∃ v, Publication ram f h.nonce y (play u b).entries (Traffic.turn h u b) j e v ∧
            Fulfilled ram f h.nonce y v z e i epoch job := by
  obtain ⟨r,z,j,step,next,_,width,bound,wire,reply⟩ := p.respond ok
  refine ⟨r,z,j,step,next,next.vacant,bound,wire,?_⟩
  intro i epoch job fits offered
  obtain ⟨e,mem,frame,lo,hi,v,pub⟩ := reply _ offered
  exact ⟨e,mem,lo,by omega,v,pub,
    fulfilled ok mem p.state.2.2.1.held step.path.live.held pub frame fits⟩

#print axioms BitJob.decoded
#print axioms BitJob.service
#print axioms Online.workloads

end FormLang.Architecture.ServiceResident
