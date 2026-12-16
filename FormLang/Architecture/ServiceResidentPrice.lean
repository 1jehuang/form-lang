import FormLang.Architecture.ServiceResidentOnline
import FormLang.Architecture.ServiceResidentMeterMax

/-!
# Exact price of the counted service slices

The counter k carried by Delivery, Sweep and Loop counts stage through
CALL, the guest including CALL/RET/INT, and staging reset through readback.
The 11,283-step retirement reset and the pre-RET scheduler body have
separate witnesses. Interrupt handling, all other controller work, serial
polling and cache fills are not assigned instruction prices here. In
particular these indices are not a cycle count for an entire boot.
-/
namespace FormLang.Architecture.ServiceResident
open Backend.X64 Sys.KResident ServiceResidentWitnessElf
open Controller (Inputs Delivery Sweep Loop)
open Sys.KService (Request)
open ServiceResidentCalls (work)
open ServicePilotRecurring (counter)
open Sys.KReady.Progress (Round)

variable {ram : BootByteWalk.Bytes} {x y : XSt} {f : Inputs} {nonce n k : Nat}
  {h : Header} {es : List Entry} {bs : List Batch} {rs : List Round}
  {input output : Bytes} {u : State}

/-- Charge the full copy even if the interpreter stops at the first invalid
opcode. Length zero skips the copy's counter initialization. -/
def price (q : Request) := ServiceResidentStage.cost q.code.length +
  (25 + Guest.meter q.input.toNat q.code) + 4126

theorem price_bounds (q : Request) (small : q.code.length ≤ 256) :
    4163 ≤ price q ∧ price q ≤ 4164 + 50*q.code.length ∧ price q ≤ 16960 := by
  have := Guest.meter_bound q.input.toNat q.code
  have := meter_max q.input q.code small
  unfold price ServiceResidentStage.cost ServiceResidentStage.copyCost
  split <;> omega

theorem peak_price (q : Request) (arg : q.input = 255) (code : q.code = peakCode) :
    price q = 16960 := by
  rw [price,arg,code,peak_length,peak_meter]
  rfl

/-- One price per entry, including zero for entries without a paid call. -/
def billed (e : Entry) : Nat := ((ServiceResidentCalls.work e).toList.map price).sum

theorem billed_total (es : List Entry) :
    (es.map billed).sum = ((es.filterMap work).map price).sum := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [List.map_cons,List.sum_cons,ih]
    cases job : work e <;> simp [billed,job]

theorem delivery_price {s t fs e} (call : Delivery ram f nonce n s t fs x e y k) :
    k = ((work e).toList.map price).sum ∧ ∀ q ∈ (work e).toList, q.code.length ≤ 256 := by
  cases eq : work e with
  | none => simp [(call.skipped eq).2.1]
  | some q =>
    obtain ⟨_,_,_,_,_,_,_,_,_,_,inv,_,_,_,cost⟩ := call.paid eq
    obtain ⟨_,ref⟩ := inv.ref.uninterrupted
    rw [ref.run.price ref.start.entry] at cost
    simpa [eq,price] using And.intro cost ref.start.entry.small

private def Priced (es : List Entry) (k : Nat) :=
  k = ((es.filterMap work).map price).sum ∧ ∀ q ∈ es.filterMap work, q.code.length ≤ 256

private theorem sweep_price {last cs ops a} (run : Sweep ram f nonce last x cs es y ops a k) :
    Priced es k := by
  induction run with
  | stop => simp [Priced]
  | @step _ _ _ _ _ _ _ e _ _ _ _ _ _ _ _ _ _ _ d _ ih =>
    obtain ⟨cost,fits⟩ := delivery_price d
    obtain ⟨total,small⟩ := ih
    have cons : ∀ rest, (e::rest).filterMap work = (work e).toList ++ rest.filterMap work := by
      cases hw : work e <;> simp [hw]
    unfold Priced
    rw [cons,List.map_append,List.sum_append,cost,total]
    exact ⟨rfl,fun q h => (List.mem_append.mp h).elim (fits q) (small q)⟩

private theorem Priced.append {tail j} (front : Priced es j) (back : Priced tail k) :
    Priced (es ++ tail) (j+k) := by
  obtain ⟨c,p⟩ := front
  obtain ⟨d,q⟩ := back
  unfold Priced
  rw [List.filterMap_append,List.map_append,List.sum_append,c,d]
  exact ⟨rfl,fun r h => (List.mem_append.mp h).elim (p r) (q r)⟩

private theorem loop_price {s ops a} (run : Loop ram f h s x bs rs es y ops a k) :
    Priced es k := by
  induction run with
  | stop => simp [Priced]
  | turn t _ ih => exact (sweep_price t.path.steps).append ih

theorem subtotal_bounds (qs : List Request) (small : ∀ q ∈ qs, q.code.length ≤ 256) :
    let k := (qs.map price).sum
    4163*qs.length ≤ k ∧ k ≤ 4164*qs.length + 50*ServiceResidentCalls.bytes qs ∧
    k ≤ 16960*qs.length := by
  induction qs with
  | nil => simp [ServiceResidentCalls.bytes]
  | cons q qs ih =>
    obtain ⟨one,rest⟩ := List.forall_mem_cons.mp small
    obtain ⟨lo,hi,peak⟩ := price_bounds q one
    have tail := ih rest
    simp only [ServiceResidentCalls.bytes,List.map_cons,List.sum_cons,List.length_cons] at tail ⊢
    omega

/-- The local bound refers only to the new batch, regardless of previous
work in this resident. -/
theorem turn_price {s b r} (a : Controller.TurnRun ram f h s x b r y k) :
    k = (((play s b).entries.filterMap work).map price).sum ∧ k ≤ 16960*b.packets.length := by
  obtain ⟨eq,small⟩ := sweep_price a.path.steps
  have upper := (subtotal_bounds _ small).2.2
  have slots := (Traffic.batch_exact a.valid).entries
  have paid : ((play s b).entries.filterMap work).length ≤ (play s b).entries.length :=
    List.length_filterMap_le _ _
  exact ⟨eq, by rw [eq]; omega⟩

private theorem Priced.bounds (paid : Priced es k) (count : counter y = (es.filterMap work).length) :
    k = ((es.filterMap work).map price).sum ∧
    4163*counter y ≤ k ∧ k ≤ 4164*counter y + 50*(es.map Entry.charge).sum ∧
    k ≤ 16960*counter y := by
  obtain ⟨eq,small⟩ := paid
  rw [eq,count,← ServiceResidentCalls.charged es]
  exact ⟨rfl,subtotal_bounds _ small⟩

/-- Price the first live sweep together with the remaining loop. -/
theorem swept_price {last cs ops a mid j k tail state ops' a'}
    (front : Sweep ram f h.nonce last x cs es mid ops a j)
    (back : Loop ram f h state mid bs rs tail y ops' a' k)
    (count : counter y = ((es ++ tail).filterMap work).length) :
    j+k = (((es ++ tail).filterMap work).map price).sum ∧
    4163*counter y ≤ j+k ∧ j+k ≤ 4164*counter y + 50*((es ++ tail).map Entry.charge).sum ∧
    j+k ≤ 16960*counter y :=
  ((sweep_price front).append (loop_price back)).bounds count

/-- Paid offers determine the price from any drained run starting at counter zero. -/
theorem drained_price {w : Backend.X64.XSt}
    (run : Controller.Drained ram f h h.start w bs rs es u y k) (zero : counter w = 0) :
    k = ((es.filterMap work).map price).sum ∧
    4163*counter y ≤ k ∧ k ≤ 4164*counter y + 50*(es.map Entry.charge).sum ∧
    k ≤ 16960*counter y := by
  have count := run.measure.count
  rw [zero,Nat.zero_add] at count
  exact (loop_price run.steps).bounds count

/-- The cost is determined by the paid offers, including on the resumed
paths. Skips contribute no guest cost. A zero-byte invocation is not a skip. -/
theorem Execution.price_exact (run : Execution ram x f input output h bs es u rs y k) :
    k = ((es.filterMap work).map price).sum ∧
    4163*counter y ≤ k ∧ k ≤ 4164*counter y + 50*(es.map Entry.charge).sum ∧
    k ≤ 16960*counter y := by
  apply drained_price run.run
  have count := run.run.measure.count
  rw [run.invoked] at count
  omega

#print axioms swept_price
#print axioms drained_price
#print axioms subtotal_bounds
#print axioms Execution.price_exact
end FormLang.Architecture.ServiceResident
