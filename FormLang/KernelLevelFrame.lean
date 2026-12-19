import FormLang.KernelLevel

/-!
# Flat native declaration frames for the Sort fragment

Read legacy and symbolic Sorts, transparent globals and commits directly
from pairs. No segment boundaries, annotated types, or conversion witnesses
are supplied to the checker. Cells project each tag-0 canonical term pointer
to its level field. The cap here is the large-frame cap. This is a block
model: no claim about interning term nodes, GC, fuel, or physical RAM.
Binders and applications are outside this fragment and fail closed here.
-/
namespace FormLang.KernelLevel.Frame

open Stage2.TermKernel

/-- Level fields of (term, type), in the same order as the global slots. -/
abbrev Cell := Nat × Nat

structure State where
  pool : Pool := []
  globals : List Cell := []
  operands : List Cell := []
  pending : Wire := []  -- reversed extended-level run, not yet terminated

def initial : State := {}

private def push (s : State) (pool : Pool) (cell : Cell) : State :=
  {s with pool, operands := cell :: s.operands, pending := []}

def store (s : State) (cell : Cell) : State :=
  {s with globals := s.globals ++ [cell], operands := []}

/-- The commit compares the target to the witness's inferred type, then
stores (witness, target). The theorem guard inspects the target's *type*. -/
def commit (s : State) (proof : Bool) : Option State :=
  match s.operands with
  | [body, target] =>
    if s.globals.length < 16384 ∧ (proof = false ∨ target.2 = 0) ∧ target.1 = body.2 then
      some (store s (body.1, target.1))
    else none
  | _ => none

private def action (s : State) (w : Pair) : Option State := do
  if w = (0, 1063) then
    let (pool, a, b) ← run s.pool (w :: s.pending).reverse
    return push s pool (a, b)
  if w.1 = 0 ∧ 1024 ≤ w.2 ∧ w.2 < 1063 ∧ s.pending.length < 255 then
    return {s with pending := w :: s.pending}
  guard s.pending.isEmpty
  if w.1 = 0 ∧ w.2 < 32 then return push s s.pool (w.2, w.2+1)
  if w.1 = 2 ∧ 0 < w.2 then
    let cell ← s.globals[w.2-1]?
    return push s s.pool cell
  if w = (7, 0) then commit s false
  else if w = (8, 0) then commit s true
  else none

/-- Two words per operand, with the same last admissible incoming SP as read. -/
def step (s : State) (w : Pair) : Option State :=
  if 100000 + 2*s.operands.length > 524282 then none else action s w

def check (tape : Wire) : Option State := do
  guard (tape.length ≤ 524288)
  let s ← tape.foldlM step initial
  guard (!s.globals.isEmpty && s.operands.isEmpty && s.pending.isEmpty)
  return s

def Good (pool : Pool) (cell : Cell) : Prop :=
  ∃ x, Ref pool cell.1 x ∧ Ref pool cell.2 (.succ x)

structure Sound (s : State) : Prop where
  valid : Valid s.pool
  globals : ∀ c ∈ s.globals, Good s.pool c
  operands : ∀ c ∈ s.operands, Good s.pool c

structure Extends (s t : State) : Prop where
  sound : Sound t
  pool : Grows s.pool t.pool
  slots : s.globals <+: t.globals

variable {s t r : State} {P Q : Pool} {c : Cell} {w : Pair} {ws : Wire}

theorem Good.keep (cell : Good P c) (growth : Grows P Q) : Good Q c := by
  obtain ⟨x, value, type⟩ := cell
  exact ⟨x, value.keep growth, type.keep growth⟩

theorem initial_sound : Sound initial :=
  ⟨valid_empty, by simp [initial], by simp [initial]⟩

theorem Sound.stay (h : Sound s) : Extends s s :=
  ⟨h, h.valid.refl, List.prefix_refl _⟩

theorem Extends.trans (h : Extends s t) (k : Extends t r) : Extends s r :=
  ⟨k.sound, h.pool.trans k.pool, h.slots.trans k.slots⟩

private theorem pushed (h : Sound s) (grow : Grows s.pool P) (value : Good P c) :
    Extends s (push s P c) := by
  refine ⟨⟨grow.ok, fun x mem => (h.globals x mem).keep grow, ?_⟩, grow, List.prefix_refl _⟩
  intro x mem
  rcases List.mem_cons.mp mem with rfl | old
  · exact value
  · exact (h.operands x old).keep grow

private theorem stored (h : Sound s) (value : Good s.pool c) : Extends s (store s c) := by
  refine ⟨⟨h.valid, ?_, by simp [store]⟩, h.valid.refl, List.prefix_append _ _⟩
  intro x mem
  rcases List.mem_append.mp mem with old | last
  · exact h.globals x old
  · cases List.mem_singleton.mp last
    exact value

/-- A literal or symbolic Sort has positive type level, regardless of
whether the value is itself Prop. Global copies retain this property. -/
theorem Good.positive (ok : Valid P) (cell : Good P c) : c.2 ≠ 0 := by
  obtain ⟨x, _, type⟩ := cell
  intro zero
  exact Nat.succ_ne_zero _ (((type.zero_iff ok).mp zero) (fun _ => 0))

/-- Success and conversion in both directions, for any stack of two known
Sorts. Distinguish the target level x from the body's value level y. -/
theorem commit_iff {body target : Cell} {x y : Expr} {proof}
    (h : Sound s) (stack : s.operands = [body, target])
    (dst : Ref s.pool target.1 x) (src : Ref s.pool body.2 (.succ y)) :
    commit s proof = some t ↔ s.globals.length < 16384 ∧ proof = false ∧
      (∀ ρ, x.eval ρ = y.eval ρ + 1) ∧ t = store s (body.1, target.1) := by
  have nz := Good.positive h.valid (h.operands target (by simp [stack]))
  have comp : target.1 = body.2 ↔ ∀ ρ, x.eval ρ = y.eval ρ + 1 := Ref.eq_iff h.valid dst src
  simp [commit, stack, nz, comp, eq_comm (a := t), and_assoc]

private theorem commit_sound {proof} (h : Sound s) (done : commit s proof = some t) :
    proof = false ∧ Extends s t := by
  have original := done
  unfold commit at done
  split at done
  · rename_i body target stack
    obtain ⟨x, dst, _⟩ := h.operands target (by simp [stack])
    obtain ⟨y, src, inferred⟩ := h.operands body (by simp [stack])
    obtain ⟨_, defin, same, rfl⟩ := (commit_iff h stack dst inferred).mp original
    exact ⟨defin, stored h ⟨y, src, dst.congr same⟩⟩
  · contradiction

/-- A single success preserves both the symbolic pool and all older global
slots. It cannot be a theorem commit. -/
theorem step_sound (h : Sound s) (done : step s w = some t) : Extends s t ∧ w ≠ (8,0) := by
  unfold step at done
  split at done
  · contradiction
  unfold action at done
  split at done
  · rename_i stop
    obtain ⟨⟨pool, a, b⟩, ran, eq⟩ := Option.bind_eq_some_iff.mp done
    cases eq
    obtain ⟨grow, x, out⟩ := run_sound h.valid ran
    exact ⟨pushed h grow ⟨x, out.term, out.inferred⟩, by simp [stop]⟩
  split at done
  · rename_i ext
    cases done
    exact ⟨⟨⟨h.valid, h.globals, h.operands⟩, h.valid.refl, List.prefix_refl _⟩,
      fun eq => by simp [eq] at ext⟩
  simp only [guard, Option.bind_eq_bind, Option.pure_def] at done
  split at done
  · simp only [Option.bind_some] at done
    split at done
    · rename_i lit
      cases done
      have small : w.2 < 16760144 := by omega
      have next : w.2 + 1 < 16760144 := by omega
      exact ⟨pushed h h.valid.refl ⟨.lit w.2, .imm small rfl, Ref.imm_of_eval next (fun _ => rfl)⟩,
        fun eq => by simp [eq] at lit⟩
    split at done
    · rename_i read
      obtain ⟨cell, found, eq⟩ := Option.bind_eq_some_iff.mp done
      cases eq
      exact ⟨pushed h h.valid.refl (h.globals cell (List.mem_of_getElem? found)),
        fun eq => by simp [eq] at read⟩
    split at done
    · rename_i defn
      exact ⟨(commit_sound h done).2, by simp [defn]⟩
    split at done
    · cases (commit_sound h done).1
    · contradiction
  · contradiction

/-- Any successful prefix, even before a later error. -/
theorem prefix_sound (h : Sound s) (done : ws.foldlM step s = some t) :
    Extends s t ∧ (8,0) ∉ ws := by
  induction ws generalizing s with
  | nil => cases done; exact ⟨h.stay, by simp⟩
  | cons w rest ih =>
    rw [List.foldlM_cons] at done
    obtain ⟨u, first, more⟩ := Option.bind_eq_some_iff.mp done
    obtain ⟨one, notProof⟩ := step_sound h first
    obtain ⟨tail, noProof⟩ := ih one.sound more
    exact ⟨one.trans tail, by simp [Ne.symm notProof, noProof]⟩

/-- The rows stored at 10000+2*i and 10001+2*i still have the same two
level fields after any further successful actions in this fragment. -/
theorem retained {i : Nat} (first : ws.foldlM step initial = some s)
    (hit : s.globals[i]? = some c) {tail : Wire} (more : tail.foldlM step s = some t) :
    t.globals[i]? = some c ∧ Good t.pool c := by
  have hs := (prefix_sound initial_sound first).1.sound
  have ext := (prefix_sound hs more).1
  refine ⟨?_, (hs.globals c (List.mem_of_getElem? hit)).keep ext.pool⟩
  obtain ⟨suffix, eq⟩ := ext.slots
  rw [← eq, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hit).choose, hit]

/-- The raw frame, not an externally segmented list, supplies the premise.
Every committed scalar pair has closed sort and term derivations for every
assignment of the four shared parameters, with no theorem assumptions. -/
theorem accepted (done : check ws = some t) :
    Valid t.pool ∧ t.globals ≠ [] ∧ t.operands = [] ∧ t.pending = [] ∧ (8,0) ∉ ws ∧
    ∀ (i : Nat) (c : Cell), t.globals[i]? = some c → ∃ x : Expr,
      Ref t.pool c.1 x ∧ Ref t.pool c.2 (.succ x) ∧
      ∀ ρ, Typing [] (.sort (x.eval ρ)) (.sort (x.eval ρ + 1)) ∧
        Typing [] (.sort (x.eval ρ + 1)) (.sort (x.eval ρ + 2)) := by
  simp only [check, guard, Option.bind_eq_bind, Option.pure_def] at done
  split at done
  · simp only [Option.bind_some] at done
    obtain ⟨u, fold, finish⟩ := Option.bind_eq_some_iff.mp done
    split at finish
    · rename_i complete
      cases finish
      obtain ⟨ext, nope⟩ := prefix_sound initial_sound fold
      simp at complete
      refine ⟨ext.sound.valid, complete.1.1, complete.1.2, complete.2, nope, ?_⟩
      intro i c found
      obtain ⟨x, val, type⟩ := ext.sound.globals c (List.mem_of_getElem? found)
      exact ⟨x, val, type, fun _ => ⟨.sort, .sort⟩⟩
    · contradiction
  · contradiction

end FormLang.KernelLevel.Frame
