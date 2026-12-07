/-! Memory-event validity for certified artifacts. Ghost metadata describes the
actual access, not a particular source-level ownership discipline. -/
namespace FormLang.Runtime.Memory

inductive Op where | read | write | free
  deriving DecidableEq

/-- A sequential allocation instance. Token identity must be fresh across reuse
of an address; `live` and initialization describe the state BEFORE the event. -/
structure Region where
  token : Nat
  base : Nat
  size : Nat
  live : Bool
  readable : Bool
  writable : Bool
  releasable : Bool
  initialized : Nat → Prop

structure Attempt where
  region : Region
  viaToken : Nat
  addr : Nat
  width : Nat
  align : Nat
  op : Op

/-- Bounds use mathematical addresses, not a wrapping machine addition.
`limit` is the end-exclusive machine address limit. The semantics supplies the
actual instruction's width/alignment, authority, provenance and region. -/
def Valid (limit : Nat) (e : Attempt) : Prop :=
  e.region.live = true ∧ e.viaToken = e.region.token ∧
  e.region.base + e.region.size ≤ limit ∧
  match e.op with
  | .free => e.region.releasable = true ∧ e.addr = e.region.base
  | op => 0 < e.width ∧ 0 < e.align ∧ e.addr % e.align = 0 ∧
    e.region.base ≤ e.addr ∧ e.addr + e.width ≤ e.region.base + e.region.size ∧
    match op with
    | .read => e.region.readable = true ∧ ∀ i < e.width, e.region.initialized (e.addr + i)
    | .write => e.region.writable = true
    | .free => False

end FormLang.Runtime.Memory
