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

/-- Two memories may differ only on protected physical bytes. -/
def AgreeOutside (protectedByte : Nat → Prop) (m m' : Ram) : Prop :=
  ∀ p, ¬ protectedByte p → m p = m' p

private theorem decode_eq {m m' : Ram} (ps : List Nat)
    (h : ∀ p ∈ ps, m p = m' p) : decode m ps = decode m' ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [decode, decode, h p (by simp), ih (fun q hq => h q (by simp [hq]))]

private theorem encode_agree {protectedByte m m'} (h : AgreeOutside protectedByte m m')
    (v : Nat) (ps : List Nat) : AgreeOutside protectedByte (encode m v ps) (encode m' v ps) := by
  induction ps generalizing m m' v with
  | nil => exact h
  | cons p ps ih =>
    simp only [encode]
    apply ih
    intro q hq
    simp only [h q hq]

theorem load_eq {protectedByte m m'} (e : Effective protectedByte) (d a n : Nat)
    (h : AgreeOutside protectedByte m m') :
    load (e.controller.env d) m a n = load (e.controller.env d) m' a n := by
  unfold load
  cases hr : resolve (e.controller.env d) .read a n with
  | error => rfl
  | ok ps =>
    apply congrArg (Except.ok (ε := Error))
    apply decode_eq
    intro p hp
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
    exact h _ fun secret => e.readExcluded d _ secret
      (e.readConfined d _ _ (((resolve_ok_iff _ _ _ _ _).mp hr).2 i hi))

private theorem step_agree {protectedByte m m'} (r : Request protectedByte)
    (h : AgreeOutside protectedByte m m') :
    AgreeOutside protectedByte (step r m).1 (step r m').1 ∧ (step r m).2 = (step r m').2 := by
  cases r with
  | read e d a n => exact ⟨h, congrArg Reply.read (load_eq e d a n h)⟩
  | write e d a n v =>
    simp only [step, store]
    cases resolve (e.controller.env d) .write a n with
    | error => exact ⟨h, rfl⟩
    | ok ps => exact ⟨encode_agree h v ps, rfl⟩

/-- Same finite requests (including environments and payloads) give identical
replies, including faults. This says nothing about timing or request selection. -/
theorem run_agree {protectedByte m m'} (rs : List (Request protectedByte))
    (h : AgreeOutside protectedByte m m') :
    AgreeOutside protectedByte (run rs m).1 (run rs m').1 ∧ (run rs m).2 = (run rs m').2 := by
  induction rs generalizing m m' with
  | nil => exact ⟨h, rfl⟩
  | cons r rs ih =>
    obtain ⟨hs, reply⟩ := step_agree r h
    obtain ⟨hr, replies⟩ := ih hs
    exact ⟨hr, by simp only [run, reply, replies]⟩

/-- Empty write ownership still permits a read-only mapping of byte zero. -/
theorem write_exclusion_insufficient :
    ∃ (c : Dma.Controller) (m m' : Ram), (∀ d p, ¬ c.owns d p) ∧
      AgreeOutside (· = 0) m m' ∧ load (c.env 0) m 0 1 ≠ load (c.env 0) m' 0 1 := by
  let env : Env := ⟨1, 1, fun _ => some ⟨0, true, false, .ram⟩⟩
  let c : Dma.Controller := ⟨fun _ => env, fun _ _ => False, by
    intro d a p hp
    cases a <;> contradiction⟩
  refine ⟨c, fun _ => 0, fun p => if p = 0 then 1 else 0, fun _ _ => id, ?_, ?_⟩
  · intro p hp
    exact (ite_eq_right hp).symm
  · change (Except.ok 0 : Except Error Nat) ≠ .ok 1
    intro eq
    cases eq

end FormLang.Hardware.ServiceDma
