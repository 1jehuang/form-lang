import FormLang.Architecture.ServiceResidentScanPrice

/-!
# Executable calibration of the resident slices

The sole transcript acceptance predicate is the existing wire oracle. Replay
its own reader to expose the accepted entries and number of turns. No mask,
owner, length, bytecode, price or ACK is supplied by the measurement plugin.
A successful result characterizes one real execution relation, not the
instruction count of any code beyond the five specified intervals.
-/
namespace FormLang.Architecture.ServiceResident
open Backend.X64 Sys.KResident ServiceResidentWitnessElf
open Controller (Inputs)
open Sys.KReady.Progress (Round)
open ServicePilotRecurring (counter)
open ServiceResidentCalls (work)
open Sys.KService (Request)

structure Bill where
  ready : Nat
  stage : Nat
  scrub : Nat
  invoke : Nat
  wrapper : Nat
  deriving DecidableEq, Repr

def Bill.service (b : Bill) := b.stage + b.scrub + b.invoke + b.wrapper

def Bill.total (b : Bill) := b.ready + b.service

def staging (q : Request) := ServiceResidentStage.cost q.code.length

def invokeBody (q : Request) := 22 + Guest.meter q.input.toNat q.code

/-- Same order as the five disjoint PC classes of scripts/kernel/count.c. -/
def quote (n : Nat) (es : List Entry) : Bill :=
  let qs := es.filterMap work
  ⟨ringPrice n es, (qs.map staging).sum, 4126 * qs.length,
    (qs.map invokeBody).sum, 3 * qs.length⟩

private theorem subtotal (qs : List Request) :
    (qs.map staging).sum + 4126 * qs.length + (qs.map invokeBody).sum + 3 * qs.length =
      (qs.map price).sum := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    simp only [List.map_cons,List.length_cons,List.sum_cons,← ih]
    unfold staging invokeBody price
    omega

theorem quote_exact (n : Nat) (es : List Entry) :
    (quote n es).service = ((es.filterMap work).map price).sum := subtotal _

private def extract (h : Header) : Nat → State → Bytes → Option (Nat × List Entry)
  | 0, _, _ => none
  | n+1, s, bs => do
    if bs = [0,0] then return (0, [])
    let (t, tail) ← readTurn h s bs
    let (rounds, es) ← extract h n t.after tail
    return (rounds+1, t.entries ++ es)

private theorem read_exact {h s input output bs es u k}
    (d : Dialogue h s input output bs es u) (bound : input.length ≤ k) :
    extract h k s input = some (bs.length,es) := by
  induction d generalizing k with
  | stop => cases k <;> simp_all [extract]
  | @turn s b rest out more es u valid _ ih =>
    have size : 2 ≤ b.bytes.length := by simp [Batch.bytes,putLE_length]
    simp only [List.length_append] at bound
    cases k with
    | zero => omega
    | succ k =>
      have read := (readTurn_iff (rest := rest)).mpr ⟨b,valid,rfl,rfl⟩
      have nonempty : b.bytes ++ (play s b).acks h.nonce ++ rest ≠ [0,0] := by
        intro eq
        rw [eq] at read
        contradiction
      rw [extract, ite_eq_right nonempty, read]
      simp [ih (k := k) (by omega)]

/-- The only inputs are the two serial byte streams, in socket order. -/
def invoice (input output : Bytes) : Option Bill := do
  let actual ← oracle input
  if actual != output then none else
    let (h, bs) ← readHeader input
    let (n, es) ← extract h bs.length h.start bs
    return quote n es

theorem invoice_of_session {input output h bs es u}
    (wire : Session input output h bs es u) : invoice input output = some (quote bs.length es) := by
  have valid := oracle_iff.mpr ⟨h,bs,es,u,wire⟩
  cases wire with
  | @run _ tail _ _ _ _ ok d =>
    have read := (readHeader_iff (rest := tail)).mpr ⟨ok,rfl⟩
    simp [invoice,valid,read,read_exact d (Nat.le_refl _)]

theorem invoice_iff {input output b} : invoice input output = some b ↔
    ∃ h bs es u, Session input output h bs es u ∧ b = quote bs.length es := by
  constructor
  · intro priced
    have ok : oracle input = some output := by
      cases read : oracle input with
      | none => simp [invoice,read] at priced
      | some out =>
        by_cases eq : out = output
        · rw [eq]
        · simp [invoice,read,eq] at priced
    obtain ⟨h,bs,es,u,wire⟩ := oracle_iff.mp ok
    exact ⟨h,bs,es,u,wire,Option.some.inj (priced.symm.trans (invoice_of_session wire))⟩
  · rintro ⟨_,_,_,_,wire,rfl⟩
    exact invoice_of_session wire

theorem Execution.invoice_exact {ram x f input output h bs es u rs y k}
    (run : Execution ram x f input output h bs es u rs y k) {b}
    (price : invoice input output = some b) :
    b.ready = Scheduler.cost (rs.flatMap Round.calls) ∧ b.service = k ∧
    b.scrub = 4126 * counter y ∧ b.wrapper = 3 * counter y ∧ b.total ≤ 272246 * bs.length := by
  rw [invoice_of_session run.wire] at price
  cases price
  have service := (quote_exact bs.length es).trans run.price_exact.1.symm
  have ready : (quote bs.length es).ready = Scheduler.cost (rs.flatMap Round.calls) :=
    run.ringPrice_exact.symm
  refine ⟨ready,service,by rw [run.invoked]; rfl,by rw [run.invoked]; rfl,?_⟩
  rw [Bill.total,ready,service]
  exact run.envelope.2.2.2.1

theorem invoice_execution (ram : BootByteWalk.Bytes) (initial : XSt) (p : ServicePilotProbeBoot.Plan)
    (f : Inputs) {input output b} : invoice input output = some b ↔
    ∃ h bs es u x rs y k, Startup.Run ram initial p x ∧
      Execution ram x f input output h bs es u rs y k ∧ b = quote bs.length es := by
  rw [invoice_iff]
  constructor
  · rintro ⟨h,bs,es,u,wire,rfl⟩
    obtain ⟨x,rs,y,k,boot,run⟩ := execute wire ram initial p f
    exact ⟨_,_,_,_,_,_,_,_,boot,run,rfl⟩
  · rintro ⟨_,_,_,_,_,_,_,_,_,run,rfl⟩
    exact ⟨_,_,_,_,run.wire,rfl⟩

#print axioms invoice_iff
#print axioms Execution.invoice_exact
#print axioms invoice_execution
end FormLang.Architecture.ServiceResident
