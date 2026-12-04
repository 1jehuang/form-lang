import FormLang.RustHalCostGen

/-!
# HAL refinement of the side-door prices (extracted `HalMapper` + `hal::cost`)

`halMayCharge c` over-approximates the hardware counters the production
`HalMapper` call for `c` can bump (generated from the Rust call graph). The
theorems below say the model price `charge c` never hides hardware work: a
price component that is 0 has no reachable counter of that kind. The converse
(the work really happens) is the runtime `sidedoor_hal::boot_selftest`.

Known exception: `map4k` may reach TLB counters, but only when it replaces a
present leaf (`map_4k_borrowed`: `!present || flush_tlb(vaddr)`); the side door
maps holes, which the boot self-test checks (`flushes == 0` for populate).
-/

namespace FormLang.RustHalLink
open FormLang FormLang.RustGen

def tlbKinds : List HalCost :=
  [.Ipi, .TlbLocalPage, .TlbLocalFull, .TlbRemotePage, .TlbRemoteFull, .Cr3Switch]

def none_of (ks l : List HalCost) : Bool := ks.all (fun k => !l.contains k)

/-- The deferred-flush premise: clearing or downgrading a leaf issues no TLB
operation, no IPI and no CR3 write (shootdown is only `flush`). -/
theorem stale_ops_no_tlb :
    none_of tlbKinds (halMayCharge .unmap4k) = true ∧
    none_of tlbKinds (halMayCharge .protect4k) = true := by decide

/-- A model call priced with no flush reaches no TLB/IPI/CR3 counter (all calls but `map4k`). -/
theorem flush_free_sound (c : MCall) (hc : c ≠ .map4k) (h0 : (charge c).get .flush = 0) :
    none_of tlbKinds (halMayCharge c) = true := by
  cases c <;> first | exact absurd rfl hc | (revert h0; decide) | rfl

/-- A model call priced with no allocation reaches no frame/page-table allocation counter. -/
theorem alloc_free_sound (c : MCall) (h0 : (charge c).get .alloc = 0) :
    none_of [.FrameAlloc, .PtPageAlloc] (halMayCharge c) = true := by
  cases c <;> first | (revert h0; decide) | rfl

/-- A model call priced with no zeroing reaches no page-zeroing counter. -/
theorem zero_free_sound (c : MCall) (h0 : (charge c).get .zero = 0) :
    none_of [.PageZeroed] (halMayCharge c) = true := by
  cases c <;> first | (revert h0; decide) | rfl

/-- `switchRoot` (snapshot/restore) does exactly one kind of hardware work: a CR3 load. -/
theorem switchRoot_only_cr3 : halMayCharge .switchRoot = [.Cr3Switch] := by decide

end FormLang.RustHalLink
