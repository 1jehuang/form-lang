import FormLang.Sys.Core
import FormLang.Design

/-!
# Lower bounds for `Sys` programs on the ISA

`SOptimal` (from `Design`) asks that a program meet its specification and that
**every** competitor meeting it costs at least as much, on every resource, from
every state. Competitors range over all `Stmt`, including `asm` blocks with
arbitrary jumps, and `optimal_on_isa` carries the result to all machine code.

General lower-bound principles (each over every source *and* machine program):

* `moves_instr`: a run that changes the state retires at least one instruction.
* `nostore_mem`: a run with no store leaves memory unchanged, so changing
  memory costs at least one store (`mem_store`).
* `noload_sim`: a run with no load cannot depend on memory: from any state with
  the same registers it runs at the same cost to the same registers. So a
  program whose result must depend on memory pays at least one load.

Optimality results:

* `alu_optimal`: `li` / `add` / `sub` are optimal for their own effect
  (cost `mk 1 0 0 0`), whenever the effect is not the identity.
* `ld_optimal`: one `ld` (cost `mk 1 1 0 0`) is optimal for loading a word.
* `sys_load_optimal`, `sys_imm_optimal`: the corresponding one-line `Sys`
  programs, and their compiled images on the machine (`*_machine`).
-/

set_option linter.deprecated false

namespace FormLang.Isa

/-- Machine runs that retire no instruction do nothing. -/
theorem steps_zero {C : List Instr} {a b : Int} {s s' : MSt} {c : Cost Res}
    (h : Steps C a s b s' c) (h0 : c.get .instr = 0) : s' = s := by
  induction h with
  | refl => rfl
  | @step pc0 s0 i _ _ _ _ _ _ _ hs _ _ =>
    have := stepI_instr i pc0 s0; rw [hs] at this
    simp only [Cost.add_get] at h0; simp only at this; omega

theorem steps_zero_pc {C : List Instr} {a b : Int} {s s' : MSt} {c : Cost Res}
    (h : Steps C a s b s' c) (h0 : c.get .instr = 0) : a = b := by
  induction h with
  | refl => rfl
  | @step pc0 s0 i _ _ _ _ _ _ _ hs _ _ =>
    have := stepI_instr i pc0 s0; rw [hs] at this
    simp only [Cost.add_get] at h0; simp only at this; omega

/-- **A state change costs at least one instruction**, for every source
program (and hence every machine program). -/
theorem moves_instr {s : Stmt} {st st' : MSt} {c : Cost Res} (h : Eval s st st' c)
    (hne : st' ≠ st) : 1 ≤ c.get .instr := by
  induction h with
  | @basic b _ => cases b <;> simp [bcost, mk]
  | seq _ _ ih1 ih2 =>
    simp only [Cost.add_get]
    next st st1 st2 _ _ _ _ =>
    by_cases e : st1 = st
    · subst e; have := ih2 hne; omega
    · have := ih1 e; omega
  | ifz_z => simp only [Cost.add_get]; show 1 ≤ 1 + _; omega
  | ifz_nz => simp only [Cost.add_get]; show 1 ≤ 1 + _ + 1; omega
  | w_z => exact absurd rfl hne
  | w_nz => simp only [Cost.add_get]; show 1 ≤ 1 + _ + 1 + _; omega
  | asm hs =>
    apply Nat.pos_of_ne_zero; intro h0; exact hne (steps_zero hs h0)

/-! ## Stores -/

theorem stepI_nostore (i : Instr) (pc : Int) (s : MSt) (h : (stepI i pc s).2.2.get .store = 0) :
    (stepI i pc s).2.1.mem = s.mem := by
  cases i with
  | basic b => cases b <;> first | rfl | (simp [stepI, bcost, mk] at h)
  | bz => rfl
  | jmp => rfl

theorem steps_nostore {C : List Instr} {a b : Int} {s s' : MSt} {c : Cost Res}
    (h : Steps C a s b s' c) (h0 : c.get .store = 0) : s'.mem = s.mem := by
  induction h with
  | refl => rfl
  | @step pc0 s0 i _ _ _ _ _ _ _ hs _ ih =>
    simp only [Cost.add_get] at h0
    have e := stepI_nostore i pc0 s0 (by rw [hs]; simp only; omega)
    rw [hs] at e; rw [ih (by omega)]; exact e

/-- **No store, no memory change.** -/
theorem nostore_mem {s : Stmt} {st st' : MSt} {c : Cost Res} (h : Eval s st st' c)
    (h0 : c.get .store = 0) : st'.mem = st.mem := by
  induction h with
  | @basic b st => cases b <;> first | rfl | (simp [bcost, mk] at h0)
  | seq _ _ ih1 ih2 => simp only [Cost.add_get] at h0; rw [ih2 (by omega), ih1 (by omega)]
  | ifz_z _ _ ih => simp only [Cost.add_get] at h0; exact ih (by simp [brC, mk] at h0; omega)
  | ifz_nz _ _ ih => simp only [Cost.add_get] at h0; exact ih (by simp [brC, mk] at h0; omega)
  | w_z => rfl
  | w_nz _ _ _ ih1 ih2 =>
    simp only [Cost.add_get] at h0; rw [ih2 (by omega), ih1 (by omega)]
  | asm hs => exact steps_nostore hs h0

theorem mem_store {s : Stmt} {st st' : MSt} {c : Cost Res} (h : Eval s st st' c)
    (hne : st'.mem ≠ st.mem) : 1 ≤ c.get .store :=
  Nat.pos_of_ne_zero fun h0 => hne (nostore_mem h h0)

/-! ## Loads -/

theorem execB_regs_noload (b : Basic) (h : (bcost b).get .load = 0) {s1 s2 : MSt}
    (hr : s1.regs = s2.regs) : (execB b s1).regs = (execB b s2).regs := by
  cases b <;> first | (simp only [execB]; rw [hr]; done) | (simp [bcost, mk] at h)

theorem stepI_sim (i : Instr) (pc : Int) {s1 s2 : MSt} (h : (stepI i pc s1).2.2.get .load = 0)
    (hr : s1.regs = s2.regs) :
    (stepI i pc s2).1 = (stepI i pc s1).1 ∧ (stepI i pc s2).2.1.regs = (stepI i pc s1).2.1.regs ∧
      (stepI i pc s2).2.2 = (stepI i pc s1).2.2 := by
  cases i with
  | basic b => exact ⟨rfl, (execB_regs_noload b h hr).symm, rfl⟩
  | bz r d => exact ⟨by simp only [stepI, hr], hr.symm, rfl⟩
  | jmp => exact ⟨rfl, hr.symm, rfl⟩

theorem steps_noload {C : List Instr} {a b : Int} {s1 s1' : MSt} {c : Cost Res}
    (h : Steps C a s1 b s1' c) (h0 : c.get .load = 0) :
    ∀ s2 : MSt, s1.regs = s2.regs → ∃ s2', Steps C a s2 b s2' c ∧ s1'.regs = s2'.regs := by
  induction h with
  | refl => intro s2 hr; exact ⟨s2, .refl, hr⟩
  | @step pc s i _ _ _ _ _ _ hf hs _ ih =>
    intro s2 hr
    simp only [Cost.add_get] at h0
    have hl : (stepI i pc s).2.2.get .load = 0 := by rw [hs]; simp only; omega
    obtain ⟨e1, e2, e3⟩ := stepI_sim i pc hl hr
    rw [hs] at e1 e2 e3
    obtain ⟨s2', h2, hr2⟩ := ih (by omega) _ e2.symm
    exact ⟨s2', .step (s' := (stepI i pc s2).2.1) hf (Prod.ext e1 (Prod.ext rfl e3)) h2, hr2⟩

/-- **No load, no dependence on memory.** -/
theorem noload_sim {s : Stmt} {st1 st1' : MSt} {c : Cost Res} (h : Eval s st1 st1' c)
    (h0 : c.get .load = 0) :
    ∀ st2 : MSt, st1.regs = st2.regs → ∃ st2', Eval s st2 st2' c ∧ st1'.regs = st2'.regs := by
  induction h with
  | @basic b st => intro st2 hr; exact ⟨_, .basic, execB_regs_noload b h0 hr⟩
  | seq _ _ ih1 ih2 =>
    intro st2 hr; simp only [Cost.add_get] at h0
    obtain ⟨m, e1, r1⟩ := ih1 (by omega) st2 hr
    obtain ⟨f, e2, r2⟩ := ih2 (by omega) m r1
    exact ⟨f, .seq e1 e2, r2⟩
  | ifz_z hz _ ih =>
    intro st2 hr; simp only [Cost.add_get] at h0
    obtain ⟨f, e, r⟩ := ih (by simp [brC, mk] at h0; omega) st2 hr
    exact ⟨f, .ifz_z (hr ▸ hz) e, r⟩
  | ifz_nz hz _ ih =>
    intro st2 hr; simp only [Cost.add_get] at h0
    obtain ⟨f, e, r⟩ := ih (by simp [brC, mk] at h0; omega) st2 hr
    exact ⟨f, .ifz_nz (hr ▸ hz) e, r⟩
  | w_z hz => intro st2 hr; exact ⟨st2, .w_z (hr ▸ hz), hr⟩
  | w_nz hz _ _ ih1 ih2 =>
    intro st2 hr; simp only [Cost.add_get] at h0
    obtain ⟨m, e1, r1⟩ := ih1 (by omega) st2 hr
    obtain ⟨f, e2, r2⟩ := ih2 (by omega) m r1
    exact ⟨f, .w_nz (hr ▸ hz) e1 e2, r2⟩
  | asm hs =>
    intro st2 hr
    obtain ⟨f, e, r⟩ := steps_noload hs h0 st2 hr
    exact ⟨f, .asm e, r⟩

/-! ## Optimality -/

/-- The specification "do exactly what instruction `b` does". -/
def effect (b : Basic) (st st' : MSt) : Prop := st' = execB b st

theorem meets_basic (b : Basic) : SMeets (effect b) (.basic b) :=
  fun _ => ⟨_, _, .basic, rfl⟩

/-- A run retiring no instruction belongs to a program that is the identity,
at zero cost, from every state. -/
theorem zero_run {s : Stmt} {st st' : MSt} {c : Cost Res} (h : Eval s st st' c)
    (h0 : c.get .instr = 0) : ∀ s0, Eval s s0 s0 0 := by
  induction h with
  | @basic b _ => cases b <;> simp [bcost, mk] at h0
  | seq _ _ ih1 ih2 =>
    simp only [Cost.add_get] at h0
    intro s0; have := Eval.seq (ih1 (by omega) s0) (ih2 (by omega) s0)
    rwa [Cost.zero_add] at this
  | ifz_z => simp only [Cost.add_get] at h0; exact absurd h0 (by show 1 + _ ≠ 0; omega)
  | ifz_nz => simp only [Cost.add_get] at h0; exact absurd h0 (by show 1 + _ + 1 ≠ 0; omega)
  | w_z => simp [brC, mk] at h0
  | w_nz => simp only [Cost.add_get] at h0; exact absurd h0 (by show 1 + _ + 1 + _ ≠ 0; omega)
  | @asm D _ _ _ hs =>
    intro s0
    have hp := steps_zero_pc hs h0
    have : D = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this; exact .asm .refl

/-- **Instruction lower bound.** Any program meeting `effect b`, where `b` is
not the identity everywhere, retires at least one instruction on *every* state. -/
theorem instr_lb {b : Basic} (hmove : ∃ st, execB b st ≠ st) {t : Stmt} (ht : SMeets (effect b) t)
    {st st2 : MSt} {c2 : Cost Res} (h2 : Eval t st st2 c2) : 1 ≤ c2.get .instr := by
  apply Nat.pos_of_ne_zero; intro h0
  obtain ⟨s0, hs0⟩ := hmove
  obtain ⟨s1, c, e, hs⟩ := ht s0
  obtain ⟨rfl, _⟩ := Eval.det e (zero_run h2 h0 s0)
  exact hs0 hs.symm

/-- **ALU optimality.** If `b` costs one plain instruction and is not the
identity on every state, no program achieving its effect is cheaper anywhere. -/
theorem alu_optimal (b : Basic) (hc : bcost b = mk 1 0 0 0) (hmove : ∃ st, execB b st ≠ st) :
    SOptimal (effect b) (.basic b) := by
  refine ⟨meets_basic b, fun t ht _ st1 st2 c1 c2 h1 h2 r => ?_⟩
  cases h1; rw [hc]
  cases r with
  | instr => exact instr_lb hmove ht h2
  | _ => exact Nat.zero_le _

theorem li_moves (rd n : Nat) : ∃ st, execB (.li rd n) st ≠ st :=
  ⟨⟨fun _ => n + 1, fun _ => 0⟩, fun h => by
    have := congrArg (fun s => s.regs rd) h; simp [execB, upd] at this⟩

theorem li_optimal (rd n : Nat) : SOptimal (effect (.li rd n)) (.basic (.li rd n)) :=
  alu_optimal _ rfl (li_moves rd n)

theorem ld_moves (rd ra : Nat) : ∃ st, execB (.ld rd ra) st ≠ st :=
  ⟨⟨fun _ => 0, fun _ => 1⟩, fun h => by
    have := congrArg (fun s => s.regs rd) h; simp [execB, upd] at this⟩

/-- **Load optimality.** One `ld` is optimal for loading a word: every
competitor pays at least one instruction *and* one load, on every state. -/
theorem ld_optimal (rd ra : Nat) : SOptimal (effect (.ld rd ra)) (.basic (.ld rd ra)) := by
  refine ⟨meets_basic _, fun t ht st st1 st2 c1 c2 h1 h2 r => ?_⟩
  cases h1
  cases r with
  | instr => exact instr_lb (ld_moves rd ra) ht h2
  | load =>
    show 1 ≤ _
    apply Nat.pos_of_ne_zero; intro h0
    obtain ⟨s1, _, e1, hs1⟩ := ht st
    obtain ⟨rfl, _⟩ := Eval.det e1 h2
    let st' : MSt := ⟨st.regs, fun a => st.mem a + 1⟩
    obtain ⟨f, ef, hr⟩ := noload_sim h2 h0 st' rfl
    obtain ⟨s2, _, e2, hs2⟩ := ht st'
    obtain ⟨rfl, _⟩ := Eval.det e2 ef
    simp only [effect] at hs1 hs2; subst hs1 hs2
    have := congrArg (fun g => g rd) hr
    simp [execB, upd, st'] at this
  | _ => exact Nat.zero_le _

end FormLang.Isa

namespace FormLang.Sys
open Isa

/-! ## In `Sys`, and on the machine -/

/-- `imm n` as the first `Sys` statement writes register 16. -/
theorem imm_gen (n : Nat) : gen (imm n) = .basic (.li 16 n) := rfl
theorem load_gen (p : Exp) : gen (load p) = .basic (.ld 16 p.reg) := rfl

/-- **`imm` is optimal**, among all source programs. -/
theorem sys_imm_optimal (n : Nat) : SOptimal (effect (.li 16 n)) (gen (imm n)) :=
  li_optimal 16 n

/-- **`load` is optimal**, among all source programs. -/
theorem sys_load_optimal (p : Exp) : SOptimal (effect (.ld 16 p.reg)) (gen (load p)) :=
  ld_optimal 16 p.reg

/-- ... and its compiled image is optimal among **all machine programs**. -/
theorem sys_imm_machine (n : Nat) : MOptimal (effect (.li 16 n)) (compile (gen (imm n))) :=
  optimal_on_isa (sys_imm_optimal n)

theorem sys_load_machine (p : Exp) : MOptimal (effect (.ld 16 p.reg)) (compile (gen (load p))) :=
  optimal_on_isa (sys_load_optimal p)

end FormLang.Sys
