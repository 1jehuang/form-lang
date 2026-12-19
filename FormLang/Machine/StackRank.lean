import FormLang.Machine.Admission

namespace FormLang.Machine.StackRank
open Proc

structure Price where
  entry : Nat → Nat
  body : String → Nat

def cut (k : Kernel.Image) (s : Site) (q : Nat) : Bool :=
  let targets := fun (name : String) => k.sites.any fun t =>
    t.pc == q && t.owner == name && (t.stmt matches .enter _ _)
  match s.owner with
  | "elfObject" => targets "elfObject"
  | "spWalk" => targets "spWalk"
  | "evScan" => targets "fdReady"
  | _ => false

/-- Include the pushed return word. The timer reserves 192 more bytes
    for the interruption. Sampling can spill one register. The other
    primitive contracts require no additional space below the incoming SP. -/
def need : Primitives.Op → Nat
  | .control .idle => 200
  | .entropy => 16
  | _ => 8

structure Good (k : Kernel.Image) (b : Price) : Prop where
  start : b.entry k.start ≤ 1800
  trap : b.entry k.trap ≤ 1800
  entry : ∀ s ∈ k.sites, ∀ a n, s.stmt = .enter a n →
    16 + (frameSize n).toNat + b.body s.owner ≤ b.entry s.pc
  call : ∀ s ∈ k.sites, ∀ q vs, s.stmt = .call q vs →
    b.entry q ≤ b.body s.owner + (if cut k s q then 336 else 0)
  minimum : ∀ s ∈ k.sites, ∀ q vs, s.stmt = .call q vs → 8 ≤ b.entry q
  port : ∀ o ∈ Primitives.ops k.raw, need o ≤ b.entry (o.pc k.raw)

/-- Bounded relaxation only guesses a witness. Failure to converge cannot certify it. -/
def price (k : Kernel.Image) : Price := Id.run do
  let entries := k.sites.filterMap fun s => match s.stmt with
    | .enter _ n => some (s.pc, s.owner, 16 + (frameSize n).toNat)
    | _ => none
  let calls := k.sites.filterMap fun s => match s.stmt with
    | .call q _ => some (s.owner, q, if cut k s q then 336 else 0)
    | _ => none
  let mut costs : Std.HashMap Nat Nat := {}
  for o in Primitives.ops k.raw do
    costs := costs.insert (o.pc k.raw) (need o)
  let mut bodies : Std.HashMap String Nat := {}
  for _ in [:24] do
    for (pc, name, base) in entries do
      costs := costs.insert pc (base + bodies.getD name 0)
    for (name, q, credit) in calls do
      bodies := bodies.insert name (max (bodies.getD name 0) (costs.getD q 0 - credit))
  return ⟨fun q => costs.getD q 0, fun name => bodies.getD name 0⟩

private def valid (k : Kernel.Image) (b : Price) (s : Site) : Bool :=
  match s.stmt with
  | .enter _ n => decide (16 + (frameSize n).toNat + b.body s.owner ≤ b.entry s.pc)
  | .call q _ => decide (b.entry q ≤ b.body s.owner + (if cut k s q then 336 else 0)) &&
      decide (8 ≤ b.entry q)
  | _ => true

def accept (k : Kernel.Image) : Bool :=
  let b := price k
  decide (b.entry k.start ≤ 1800) && decide (b.entry k.trap ≤ 1800) &&
    k.sites.all (valid k b) &&
    (Primitives.ops k.raw).all fun o => decide (need o ≤ b.entry (o.pc k.raw))

theorem sound {k} (h : accept k = true) : Good k (price k) := by
  simp only [accept, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨start, trap⟩, sites⟩, ports⟩ := h
  refine ⟨start, trap, ?_, ?_, ?_, ports⟩
  · intro s hs a n e
    simpa only [valid, e, decide_eq_true_eq] using sites s hs
  · intro s hs q vs e
    have v := sites s hs
    simp only [valid, e, Bool.and_eq_true, decide_eq_true_eq] at v
    exact v.1
  · intro s hs q vs e
    have v := sites s hs
    simp only [valid, e, Bool.and_eq_true, decide_eq_true_eq] at v
    exact v.2

end FormLang.Machine.StackRank
