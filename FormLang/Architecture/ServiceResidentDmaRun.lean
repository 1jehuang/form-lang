import FormLang.Architecture.ServiceResidentDmaWalk

/-! Sequential interleavings. Each event is one full `BootByteWalk.walkBytes`
from a resident job root, or one whole `ServiceDma.Effective` request. The
latter fixes translation for that request and excludes both reads and writes
of reserved bytes. Controllers may change between events. The list must
account for *all* accesses during the interval: no races, bypasses, unchecked
peer transfers, CPU data stores, or other RAM changes. These are hypotheses
on a trace, not claims about device configuration or hardware enforcement. -/
namespace FormLang.Architecture.ServiceResidentDma
open Hardware ServiceResidentPages
open BootByteWalk (Bytes)
open Sys.KBootPages (Tenant)
open ServicePilotDenied (TableByte)
open ServiceDma (AgreeOutside Reply Request)

inductive Event where
  | page (t : Tenant) (v : Nat)
  | dma (r : Request reserved)

/-- There is just one RAM. A faulting walk, too, supplies its actual post-RAM
for the next event. Only the device's replies are collected. -/
def run (b : ByteArray) : List Event → Bytes → Bytes × List Reply
  | [], m => (m, [])
  | .page t v :: s, m => run b s (advance b m (t,v))
  | .dma r :: s, m =>
    let a := ServiceDma.step r m
    let z := run b s a.1
    (z.1, a.2 :: z.2)

def walks : List Event → List (Tenant × Nat)
  | [] => []
  | .page t v :: s => (t,v) :: walks s
  | .dma _ :: s => walks s

def requests : List Event → List (Request reserved)
  | [] => []
  | .page _ _ :: s => requests s
  | .dma r :: s => r :: requests s

theorem run_append (b : ByteArray) (s t : List Event) (m : Bytes) :
    run b (s ++ t) m =
      let a := run b s m
      let z := run b t a.1
      (z.1, a.2 ++ z.2) := by
  induction s generalizing m with
  | nil => rfl
  | cons op s ih => cases op <;> simp only [List.cons_append, run, ih]

/-- Exact separation of the two projections, including the walk's A marks,
all exterior writes and the ordered device replies (successes and faults). -/
structure Separated (output : Bytes × List Reply) (quiet : Bytes) (devices : Bytes × List Reply) : Prop where
  inside : Same output.1 quiet
  outside : AgreeOutside reserved output.1 devices.1
  replies : output.2 = devices.2

variable {b : ByteArray} {m n d : Bytes}

theorem factor (s : List Event) (h : Ready b n) (e : Same m n) (out : AgreeOutside reserved m d) :
    Separated (run b s m) ((walks s).foldl (advance b) n) (ServiceDma.run (requests s) d) := by
  induction s generalizing m n d with
  | nil => exact ⟨e, out, rfl⟩
  | cons op s ih =>
    cases op with
    | page t v =>
      rw [run, walks, requests, List.foldl_cons]
      apply ih (h.after (t,v))
      · simp only [advance]
        exact (e.walk h t v).post
      · intro p hp
        simp only [advance]
        exact ((e.ready h).keep t v p (fun a => hp (protected_table a))).trans (out p hp)
    | dma r =>
      have frame : Same (ServiceDma.step r m).1 m := traffic ⟨[r], rfl⟩
      obtain ⟨outside, reply⟩ := ServiceDma.run_agree [r] out
      simp only [ServiceDma.run] at outside reply
      have rest := ih (m := (ServiceDma.step r m).1) h (fun p hp => (frame p hp).trans (e p hp)) outside
      simp only [run, walks, requests, ServiceDma.run]
      exact ⟨rest.inside, rest.outside, by rw [(List.cons.inj reply).1, rest.replies]⟩

/-- Holds at every finite cut, even if both roots were used and some walks
faulted. Exact byte equality to the input excludes the two table blocks. -/
theorem history (h : Ready b m) (s : List Event) :
    Ready b (run b s m).1 ∧
    ∀ p, reserved p → (∀ t, ¬ TableByte t p) → (run b s m).1 p = m p := by
  have same := (factor (m := m) (d := m) s h (fun _ _ => rfl) (fun _ _ => rfl)).inside
  exact ⟨same.ready (h.history _), fun p hp off => (same p hp).trans (h.frame _ p off)⟩

/-- A device cannot distinguish two ready memories with the same exterior,
even with different images and different intervening walks. Compare the same
ordered requests, including environments and payloads. Not a statement about
request selection, timing, CPU-visible observations, or any side channel. -/
theorem replies {b' : ByteArray} (h : Ready b m) (h' : Ready b' n)
    (out : AgreeOutside reserved m n) {s t : List Event} (same : requests s = requests t) :
    AgreeOutside reserved (run b s m).1 (run b' t n).1 ∧ (run b s m).2 = (run b' t n).2 := by
  have left := factor s h (fun _ _ => rfl) out
  have right := factor (m := n) (d := n) t h' (fun _ _ => rfl) (fun _ _ => rfl)
  rw [same] at left
  exact ⟨fun p hp => (left.outside p hp).trans (right.outside p hp).symm,
    left.replies.trans right.replies.symm⟩

end FormLang.Architecture.ServiceResidentDma
