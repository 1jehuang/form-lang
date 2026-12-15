import FormLang.Hardware.Dma

/-! Sequential DMA at the service's physical byte boundary. The no-bypass
precondition is that the entire interval is described by `Traffic`: each
request uses its effective translation for the whole operation, with no
other writes, unchecked accesses or peer-to-peer transfers. Controllers may
change between requests. No actual device or IOMMU is certified here. -/
namespace FormLang.Hardware.ServiceDma
open MemoryAccess

/-- `Dma.Controller.owns` bounds successful writes. Reads can have a
different domain, which must also exclude every protected physical byte. -/
structure Effective (protectedByte : Nat → Prop) where
  controller : Dma.Controller
  readable : Nat → Nat → Prop
  readConfined : ∀ d a p, check (controller.env d) .read a = .ok p → readable d p
  readExcluded : ∀ d p, protectedByte p → ¬ readable d p
  writeExcluded : ∀ d p, protectedByte p → ¬ controller.owns d p

inductive Request (protectedByte : Nat → Prop) where
  | read (e : Effective protectedByte) (d a n : Nat)
  | write (e : Effective protectedByte) (d a n value : Nat)

inductive Reply where
  | read (result : Except Error Nat)
  | written
  | writeFault (err : Error)

/-- Failed stores have no effect: `store` resolves the entire range first. -/
def step {protectedByte} (r : Request protectedByte) (m : Ram) : Ram × Reply :=
  match r with
  | .read e d a n => (m, .read (load (e.controller.env d) m a n))
  | .write e d a n value =>
    match store (e.controller.env d) m a n value with
    | .ok next => (next, .written)
    | .error err => (m, .writeFault err)

def run {protectedByte} : List (Request protectedByte) → Ram → Ram × List Reply
  | [], m => (m, [])
  | r :: rs, m =>
    let s := step r m
    let rest := run rs s.1
    (rest.1, s.2 :: rest.2)

/-- Forget the replies when only a physical frame is needed. -/
def Traffic (protectedByte : Nat → Prop) (before after : Ram) : Prop :=
  ∃ rs : List (Request protectedByte), (run rs before).1 = after

private theorem step_preserved {protectedByte} (r : Request protectedByte) (m : Ram)
    (p : Nat) (h : protectedByte p) : (step r m).1 p = m p := by
  cases r with
  | read => rfl
  | write e d a n value =>
    simp only [step]
    cases hs : store (e.controller.env d) m a n value with
    | error => rfl
    | ok next => exact Dma.isolated e.controller d a n value p m next hs (e.writeExcluded d p h)

theorem preserved {protectedByte before after} (t : Traffic protectedByte before after)
    (p : Nat) (h : protectedByte p) : after p = before p := by
  obtain ⟨rs, rfl⟩ := t
  induction rs generalizing before with
  | nil => rfl
  | cons r rs ih => exact (ih (before := (step r before).1)).trans (step_preserved r before p h)

end FormLang.Hardware.ServiceDma
