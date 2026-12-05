import FormLang.Sys.Arena
import Std.Do
import Std.Tactic.Do

/-!
# Bridge from `Stmt` to Std.Do, so `mvcgen` discharges `Triple` goals

`denote s : StateM MSt Unit` is the straight-line meaning of `s` as an ordinary
Lean state monad program (`basic b ↦ modify (execB b)`, `seq ↦ bind`). It agrees
with `srun` on every state (`denote_run`), so a Std.Do triple about `denote s`
is a `Triple` about `s` with the exact cost `scost s` (`Triple.of_do`), which
then transfers to the ISA by `Triple.isa`.

Workflow: state the spec as `⦃⌜P⌝⦄ denote s ⦃⇓ _ st => ⌜Q st⌝⦄`, run
`mvcgen` (after unfolding `gen` to its `Stmt`) and close the VCs (`simp [execB, upd]`).
-/

set_option linter.deprecated false

namespace FormLang.Sys.Wp
open Isa Std.Do

/-- Straight-line meaning of `Stmt` in `StateM MSt`. -/
def denote : Stmt → StateM MSt Unit
  | .basic b => modify (execB b)
  | .seq s t => do denote s; denote t
  | _ => pure ()

@[simp] theorem denote_basic (b : Basic) : denote (.basic b) = modify (execB b) := rfl
@[simp] theorem denote_seq (s t : Stmt) : denote (.seq s t) = (do denote s; denote t) := rfl

theorem denote_run : ∀ (s : Stmt) (st : MSt), (denote s).run st = ((), srun s st)
  | .basic _, _ => rfl
  | .seq s t, st => by
    show (do denote s; denote t).run st = _
    simp [StateT.run_bind, denote_run s, denote_run t, srun]; rfl
  | .ifz .., _ => rfl
  | .whilenz .., _ => rfl
  | .asm _, _ => rfl

/-- **Bridge.** A Std.Do triple about `denote s` (proved e.g. by `mvcgen`) is a
`Triple` about `s` with exact cost `scost s`. -/
theorem Triple.of_do {P : MSt → Prop} {s : Stmt} {Q : MSt → Cost Res → Prop}
    (hs : Straight s = true)
    (h : ⦃fun st => ⌜P st⌝⦄ denote s ⦃⇓ _ st => ⌜Q st (scost s)⌝⦄) : Isa.Triple P s Q := by
  intro st hp
  refine ⟨srun s st, scost s, straight_eval s hs st, ?_⟩
  have := h st hp
  have e := denote_run s st
  simp [wp] at this
  simp only [e] at this; exact this

/-- The same for a `Sys` generator: machine-level result with exact cost. -/
theorem sys_of_do {α} {P : MSt → Prop} (m : Sys α) {Q : MSt → Cost Res → Prop}
    (hs : Straight (gen m) = true)
    (h : ⦃fun st => ⌜P st⌝⦄ denote (gen m) ⦃⇓ _ st => ⌜Q st (scost (gen m))⌝⦄)
    (st : MSt) (hp : P st) :
    ∃ st' c, Steps (compile (gen m)) 0 st (compile (gen m)).length st' c ∧ Q st' c :=
  Isa.Triple.isa (Triple.of_do hs h) st hp

/-! ## Example: memory swap, verified by `mvcgen` -/

/-- Swap the words at the addresses in registers 0 and 1. -/
def swap : Sys Unit := do
  let x ← load (arg 0)
  let y ← load (arg 1)
  store (arg 0) y
  store (arg 1) x

theorem swap_code : gen swap =
    .seq (.seq (.seq (.basic (.ld 16 0)) (.basic (.ld 17 1))) (.basic (.st 0 17)))
      (.basic (.st 1 16)) := rfl

theorem swap_do (a b u v : Nat) (hab : a ≠ b) :
    ⦃fun st => ⌜st.regs 0 = a ∧ st.regs 1 = b ∧ st.mem a = u ∧ st.mem b = v⌝⦄
      denote (gen swap)
    ⦃⇓ _ st => ⌜st.mem a = v ∧ st.mem b = u⌝⦄ := by
  rw [swap_code]
  mvcgen
  simp_all [execB, upd]

/-- **Swap on the machine**, from the `mvcgen` proof: exact cost two loads,
two stores. -/
theorem swap_isa (a b u v : Nat) (hab : a ≠ b) (st : MSt)
    (hp : st.regs 0 = a ∧ st.regs 1 = b ∧ st.mem a = u ∧ st.mem b = v) :
    ∃ st' c, Steps (compile (gen swap)) 0 st (compile (gen swap)).length st' c ∧
      st'.mem a = v ∧ st'.mem b = u ∧ c = mk 4 2 2 0 :=
  sys_of_do swap (Q := fun st c => st.mem a = v ∧ st.mem b = u ∧ c = mk 4 2 2 0) rfl
    (by
      have h := swap_do a b u v hab
      have hc : scost (gen swap) = mk 4 2 2 0 := by
        rw [swap_code]; decide
      simp only [hc, and_true]; exact h)
    st hp

end FormLang.Sys.Wp
