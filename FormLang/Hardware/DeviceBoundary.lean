import Std

/-! Abstract device/environment contracts, not an implementation of a named
XPS interrupt controller or disk. Interrupts here are independent latched
vectors; pending/enable are only a delivery *permission*, never a deadline.
The storage contract below is for write-back media with a successful full
flush, stable retained media, and independently atomic blocks. Other devices
need a different contract (e.g. torn sectors or volatile host caches). -/
namespace FormLang.Hardware.DeviceBoundary

structure Irq where
  enabled : Bool
  pending : Fin 256 → Bool

def raise (s : Irq) (v : Fin 256) : Irq :=
  {s with pending := fun i => if i = v then true else s.pending i}

inductive Delivery : Irq → Option (Fin 256) → Irq → Prop where
  | wait (s) : Delivery s none s
  | take (s v) (enabled : s.enabled = true) (pending : s.pending v = true) :
      Delivery s (some v) {s with pending := fun i => if i = v then false else s.pending i}

theorem delivered_only_if {s t : Irq} {v} (h : Delivery s (some v) t) :
    s.enabled = true ∧ s.pending v = true ∧ t.pending v = false := by
  cases h with | take _ he hp => exact ⟨he, hp, by simp⟩

abbrev Media := Nat → UInt64
structure Storage where
  durable : Media
  pending : Nat → Option UInt64

def visible (s : Storage) (i : Nat) := (s.pending i).getD (s.durable i)
def write (s : Storage) (i : Nat) (v : UInt64) : Storage :=
  {s with pending := fun j => if j = i then some v else s.pending j}
def flush (s : Storage) : Storage := ⟨visible s, fun _ => none⟩
/-- No assumption that unflushed writes are always lost or always survive.
Single pending overwrite per block since flush in this crash projection. -/
def crashAllowed (s : Storage) (after : Media) :=
  ∀ i, after i = s.durable i ∨ after i = visible s i

theorem flushed_survives (s : Storage) (after : Media) (h : crashAllowed (flush s) after) :
    after = visible s := by
  funext i; simpa [flush, visible] using h i

theorem unflushed_ambiguous (s : Storage) (i : Nat) (v : UInt64) (diff : s.durable i ≠ v) :
    ∃ a b, crashAllowed (write s i v) a ∧ crashAllowed (write s i v) b ∧ a i ≠ b i := by
  exact ⟨s.durable, visible (write s i v), fun _ => Or.inl rfl, fun _ => Or.inr rfl,
    by simpa [visible, write] using diff⟩

end FormLang.Hardware.DeviceBoundary
