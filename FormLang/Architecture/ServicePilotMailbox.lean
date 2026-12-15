import FormLang.Architecture.ServicePilotHistory
import FormLang.Architecture.ServicePilotMailAdmission

/-! The two-channel, serialized mailbox and one-load pilot execution share
one ordered invocation stream. Every invocation returns its committed value
from the machine registers. This is a refinement of the logical service under
trusted admission, not the C compiler, memory ordering or physical slot I/O.
The controller's bank and slots are still logical state. Only its guest ABI
placements and the corresponding calls are projected onto the pilot machine.
Both channels use the normal guest in A, not a paired A/B dispatch. -/
namespace FormLang.Architecture.ServicePilotMailbox
open Backend.X64 (XSt W64)
open Sys.KService Sys.KServiceMailbox
open Sys.KServiceABI (unpack)
open Sys.KServiceSession (Frame frame)
open BootByteWalk (Bytes)
open ServicePilotHistory (History Schedule bytes expected)
open ServicePilotRecurring (Live Cleared counter boot)
open ServicePilotLoadedRequest (initial)
open ServicePilotMailAdmission (Filter invoked extract)

def bank (d : Device) := (unpack d.words).state.bank

def selected (d : Device) (es : List Event) := (committed d es).filter (fun p => invoked p.2)

def calls (d : Device) (es : List Event) := (selected d es).filterMap (fun p => p.1.decode)

def replies (d : Device) (es : List Event) := (selected d es).map Prod.snd

/-- No externally chosen list of guest inputs or claimed successes. The
exact decoding of the committed log works even for mixed invalid inputs,
overflow, stale tickets, cancellations and backpressure. -/
theorem admission (d : Device) (es : List Event) :
    Filter (bank d) (committedFrames d es) (committedReceipts d es)
      (bank (es.foldl act d)) (calls d es) (replies d es) := by
  obtain ⟨qs,h⟩ := extract (committed_history d es).refines.1
  have log : committed d es = (committedFrames d es).zip ((committedReceipts d es).map Prod.snd) :=
    List.zip_of_prod rfl (by rw [committedReceipts, List.map_map]; rfl)
  have q : calls d es = qs := by rw [calls,selected,log]; exact h.projection.2
  have r : replies d es = qs.map ServicePilotMailAdmission.answer := by
    rw [replies,selected,h.committed,List.map_snd_zip (by simp)]
  rw [q,r]; exact h

theorem ordered (d : Device) (es : List Event) :
    selected d es = ((calls d es).map frame).zip (replies d es) ∧
    replies d es = (calls d es).map expected :=
  ⟨(admission d es).committed,(admission d es).answers⟩

private theorem frames {w fs rs u} (h : Sys.KServiceABI.History w fs rs u) :
    ∀ f ∈ fs, f.owner ≤ 1 := by
  induction h with
  | nil => simp
  | @cons _ _ i _ _ _ _ _ _ _ _ _ _ _ ih =>
    exact List.forall_mem_cons.mpr ⟨by change i.toNat ≤ 1; cases i <;> decide, ih⟩

private theorem owners {s fs rs t qs ans} (h : Filter s fs rs t qs ans)
    (ok : ∀ f ∈ fs, f.owner ≤ 1) : ∀ q ∈ qs, q.owner ≤ 1 := by
  induction h with
  | nil => simp
  | malformed _ _ ih | denied _ _ _ _ ih => exact ih (List.forall_mem_cons.mp ok).2
  | invoke dec _ _ _ ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp ok
    exact List.forall_mem_cons.mpr ⟨by rw [(Frame.bounds dec).1]; exact head,ih tail⟩

private theorem partition (qs : List Request) (two : ∀ q ∈ qs, q.owner ≤ 1) :
    bytes qs = bytes (qs.filter fun q => 0 == q.owner) + bytes (qs.filter fun q => 1 == q.owner) := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp two
    have t := ih tail
    rcases (show q.owner = 0 ∨ q.owner = 1 by omega) with a | a <;>
      simp [bytes,a] at t ⊢ <;> omega

def fuel (d : Device) := d.words.aFuel.toNat + d.words.bFuel.toNat

theorem debit (d : Device) (es : List Event) :
    fuel (es.foldl act d) + bytes (calls d es) = fuel d ∧
    (es.foldl act d).words.slots.toNat + (calls d es).length ≤ d.words.slots.toNat := by
  have h := admission d es
  constructor
  · have a : (es.foldl act d).words.aFuel.toNat + bytes ((calls d es).filter fun q => 0 == q.owner) =
        d.words.aFuel.toNat := h.fuel 0
    have b : (es.foldl act d).words.bFuel.toNat + bytes ((calls d es).filter fun q => 1 == q.owner) =
        d.words.bFuel.toNat := h.fuel 1
    have p := partition _ (owners h (frames (committed_history d es)))
    unfold fuel; omega
  · exact Nat.le_trans (Nat.add_le_add_left h.length _) (Nat.le_of_eq (committed_counts d es).1)

/-- No wrap even if the logical mailbox starts with maximal unsigned credits.
The real counter increments on invalid bytecode too, not on every poll. -/
theorem fits (d : Device) (es : List Event) : (calls d es).length < W64 :=
  Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left _ _) (debit d es).2) d.words.slots.toNat_lt_size

abbrev Execution (ram : Bytes) (f : Schedule) (x : XSt) (d : Device) (es : List Event)
    (y : XSt) (n : Nat) := History ram f 0 (initial ram x) (calls d es) (replies d es) y n

variable {ram : Bytes} {f : Schedule} {x y : XSt} {d : Device} {es : List Event} {n : Nat}

structure Result (d : Device) (es : List Event) (y : XSt) (n : Nat) : Prop where
  live : Live y
  clean : calls d es ≠ [] → Cleared y
  count : counter y = (calls d es).length
  receipt : selected d es = ((calls d es).map frame).zip (replies d es)
  fuel : ∀ i, (bank (es.foldl act d) i).fuel + bytes ((calls d es).filter fun q => i == q.owner) =
    (bank d i).fuel
  cost : n ≤ 95*(ServicePilotMailbox.fuel d - ServicePilotMailbox.fuel (es.foldl act d)) + 78*counter y
  slots : n ≤ 24398*(d.words.slots.toNat - (es.foldl act d).words.slots.toNat)

theorem result (h : Execution ram f x d es y n) : Result d es y n := by
  obtain ⟨live,zero⟩ := boot ram x
  have r := h.result live (by rw [zero]; decide)
  have count : counter y = (calls d es).length := by
    rw [r.count,zero,Nat.zero_add,Nat.mod_eq_of_lt (fits d es)]
  obtain ⟨spent,slots⟩ := debit d es
  have bounds := r.cost
  exact ⟨r.live,r.clean,count,(ordered d es).1,(admission d es).fuel,by omega,by omega⟩

/-- Totality over the *actual* committed log of any finite sequence of events.
No hypothesis of successful guest execution, reset or successful poll. -/
theorem execute (ram : Bytes) (f : Schedule) (x : XSt) (d : Device) (es : List Event) :
    ∃ y n, Execution ram f x d es y n ∧ Result d es y n := by
  obtain ⟨y,n,h,_⟩ := ServicePilotHistory.loaded ram x f _ (admission d es).small
  rw [← (ordered d es).2] at h
  exact ⟨y,n,h,result h⟩

theorem log_append (d : Device) (as bs : List Event) :
    committed d (as++bs) = committed d as ++ committed (as.foldl act d) bs := by
  induction as generalizing d with
  | nil => rfl
  | cons e as ih => rw [List.cons_append,committed,committed,ih,List.append_assoc,List.foldl_cons]

theorem calls_append (d : Device) (as bs : List Event) :
    calls d (as++bs) = calls d as ++ calls (as.foldl act d) bs := by
  simp only [calls,selected,log_append,List.filter_append,List.filterMap_append]

/-- An arbitrary offer/poll/release cut, even with pending and ready slots.
The same execution continues on the exact earlier return state, not just a
machine with the same counter or account totals. -/
theorem cut {as bs : List Event} (h : Execution ram f x d (as++bs) y n) :
    let mid := as.foldl act d
    ∃ z k l, Execution ram f x d as z k ∧ Result d as z k ∧
      History ram f (counter z) z (calls mid bs) (replies mid bs) y l ∧ n = k+l := by
  intro mid
  unfold Execution at h
  rw [calls_append] at h
  obtain ⟨z,rs,ts,k,l,left,right,_,cost⟩ := h.split
  obtain ⟨live,zero⟩ := boot ram x
  rw [(left.result live (by rw [zero]; decide)).answers,← (ordered d as).2] at left
  have r := result left
  have bound : counter z < W64 := by rw [r.count]; exact fits d as
  rw [(right.result r.live bound).answers,← (ordered mid bs).2,Nat.zero_add,← r.count] at right
  exact ⟨z,k,l,left,r,right,cost⟩

#print axioms admission
#print axioms ordered
#print axioms debit
#print axioms result
#print axioms execute
#print axioms cut
#print axioms log_append

end FormLang.Architecture.ServicePilotMailbox
