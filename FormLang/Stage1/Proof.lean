import FormLang.Stage1.Main

/-!
# Stage 1 correctness: the worklist invariant

Abstract worklist items (`Item`) are related to the 3-word records on the
memory stack. `Good` is the memory/register layout invariant, `Valid` says every
pending subtree is still serialized in the (never written) input copy, and the
algorithmic invariant is `done ++ outW W = assemble (compile s)`.
-/

set_option linter.deprecated false

namespace FormLang.SelfHost.Stage1
open Isa

inductive Item
  | comp (a : Nat) (s : Stmt)
  | jmp (a b : Nat)

def Item.enc : Item → List Nat
  | .comp a _ => [0, a, a]
  | .jmp a b => [1, a, b]

def Item.out : Item → List Nat
  | .comp _ s => assemble (compile s)
  | .jmp a b => [7, a, b, 0]

def sz : Stmt → Nat
  | .basic _ => 1
  | .seq s t => 1 + sz s + sz t
  | .ifz _ s t => 2 + sz s + sz t
  | .whilenz _ s => 2 + sz s
  | .asm _ => 1

def Item.wt : Item → Nat
  | .comp _ s => sz s
  | .jmp .. => 1

def stk (W : List Item) : List Nat := W.reverse.flatMap Item.enc
def outW (W : List Item) : List Nat := W.flatMap Item.out
def wtW (W : List Item) : Nat := (W.map Item.wt).sum

@[simp] theorem enc_length (it : Item) : it.enc.length = 3 := by cases it <;> rfl
@[simp] theorem stk_nil : stk [] = [] := rfl
@[simp] theorem stk_cons (it : Item) (W : List Item) : stk (it :: W) = stk W ++ it.enc := by
  simp [stk]
@[simp] theorem stk_length (W : List Item) : (stk W).length = 3 * W.length := by
  induction W with
  | nil => rfl
  | cons it W ih => simp [ih]; omega
@[simp] theorem outW_nil : outW [] = [] := rfl
@[simp] theorem outW_cons (it : Item) (W : List Item) : outW (it :: W) = it.out ++ outW W := by
  simp [outW]
@[simp] theorem wtW_nil : wtW [] = 0 := rfl
@[simp] theorem wtW_cons (it : Item) (W : List Item) : wtW (it :: W) = it.wt + wtW W := by
  simp [wtW]

structure Ctx where
  M : Nat → Nat
  Bb : Nat
  SB : Nat
  tot : List Nat

/-- Layout invariant: stack at `SB` holds `W`, input copy intact, `done` written at `OUT`. -/
def Good (c : Ctx) (W : List Item) (done : List Nat) (st : MSt) : Prop :=
  st.regs 10 = c.SB ∧ st.regs 8 = c.SB + 3 * W.length ∧ At st.mem c.SB (stk W) ∧
  (∀ x, c.Bb ≤ x → x < c.SB → st.mem x = c.M x) ∧
  st.regs 9 = OUT + done.length ∧ At st.mem OUT done ∧ OUT + c.tot.length ≤ c.Bb ∧ c.Bb ≤ c.SB ∧
  done.length ≤ c.tot.length

/-- Every pending subtree is serialized inside the input copy. -/
def Valid (c : Ctx) (W : List Item) : Prop :=
  ∀ a s, Item.comp a s ∈ W → At c.M a (ser s) ∧ c.Bb ≤ a ∧ a + (ser s).length ≤ c.SB

theorem good_out {c : Ctx} {W : List Item} {done xs : List Nat} {st st' : MSt}
    (hg : Good c W done st) (hb : done.length + xs.length ≤ c.tot.length)
    (h8 : st'.regs 8 = st.regs 8) (h10 : st'.regs 10 = st.regs 10)
    (h9 : st'.regs 9 = st.regs 9 + xs.length) (hat : At st'.mem (st.regs 9) xs)
    (hm : ∀ x, x < st.regs 9 ∨ st.regs 9 + xs.length ≤ x → st'.mem x = st.mem x) :
    Good c W (done ++ xs) st' := by
  obtain ⟨g10, g8, gs, gM, g9, go, gt, gB, gd⟩ := hg
  refine ⟨by omega, by omega, At_frame gs fun k h1 h2 => hm k (by simp at h2; omega),
    fun x h1 h2 => by rw [hm x (by omega)]; exact gM x h1 h2, by simp; omega, ?_, gt, gB, by simp; omega⟩
  rw [At_append]
  exact ⟨At_frame go fun k h1 h2 => hm k (by omega), At_eq hat (by omega)⟩

theorem good_push {c : Ctx} {W : List Item} {done : List Nat} {st st' : MSt} (it : Item)
    (hg : Good c W done st)
    (h8 : st'.regs 8 = st.regs 8 + 3) (h10 : st'.regs 10 = st.regs 10)
    (h9 : st'.regs 9 = st.regs 9) (hat : At st'.mem (st.regs 8) it.enc)
    (hm : ∀ x, x < st.regs 8 ∨ st.regs 8 + 3 ≤ x → st'.mem x = st.mem x) :
    Good c (it :: W) done st' := by
  obtain ⟨g10, g8, gs, gM, g9, go, gt, gB, gd⟩ := hg
  refine ⟨by omega, by simp; omega, ?_, fun x h1 h2 => by rw [hm x (by omega)]; exact gM x h1 h2,
    by omega, At_frame go fun k h1 h2 => hm k (by omega), gt, gB, gd⟩
  rw [stk_cons, At_append]
  exact ⟨At_frame gs fun k h1 h2 => hm k (by simp at h2; omega), At_eq hat (by simp; omega)⟩

theorem good_top {c : Ctx} {it : Item} {W : List Item} {done : List Nat} {st : MSt}
    (hg : Good c (it :: W) done st) : At st.mem (c.SB + 3 * W.length) it.enc := by
  obtain ⟨-, -, gs, -⟩ := hg
  rw [stk_cons, At_append] at gs
  exact At_eq gs.2 (by simp)

theorem good_pop {c : Ctx} {it : Item} {W : List Item} {done : List Nat} {st st' : MSt}
    (hg : Good c (it :: W) done st) (hm : st'.mem = st.mem)
    (h8 : st'.regs 8 = c.SB + 3 * W.length) (h10 : st'.regs 10 = st.regs 10)
    (h9 : st'.regs 9 = st.regs 9) : Good c W done st' := by
  obtain ⟨g10, g8, gs, gM, g9, go, gt, gB, gd⟩ := hg
  rw [stk_cons, At_append] at gs
  refine ⟨by omega, h8, hm ▸ gs.1, hm ▸ gM, by omega, hm ▸ go, gt, gB, gd⟩

/-- Registers 8, 9, 10 and memory unchanged: still `Good`. -/
theorem good_same {c : Ctx} {W : List Item} {done : List Nat} {st st' : MSt}
    (hg : Good c W done st) (hm : st'.mem = st.mem) (h8 : st'.regs 8 = st.regs 8)
    (h9 : st'.regs 9 = st.regs 9) (h10 : st'.regs 10 = st.regs 10) : Good c W done st' := by
  obtain ⟨g10, g8, gs, gM, g9, go, gt, gB, gd⟩ := hg
  exact ⟨by omega, by omega, hm ▸ gs, hm ▸ gM, by omega, hm ▸ go, gt, gB, gd⟩

/-- The input of a pending subtree can be read from the live memory. -/
theorem good_read {c : Ctx} {W : List Item} {done : List Nat} {st : MSt} {a : Nat} {s : Stmt}
    (hg : Good c W done st) (hv : At c.M a (ser s) ∧ c.Bb ≤ a ∧ a + (ser s).length ≤ c.SB) :
    At st.mem a (ser s) :=
  fun i hi => by rw [hg.2.2.2.1 _ (by omega) (by omega)]; exact hv.1 i hi

/-- Post-state of one iteration: a strictly lighter worklist. -/
def Post (c : Ctx) (n : Nat) (st : MSt) : Prop :=
  ∃ W done, wtW W < n ∧ Good c W done st ∧ Valid c W ∧ done ++ outW W = c.tot

/-- Evaluate straight-line code symbolically. -/
macro "lsimp" : tactic => `(tactic|
  simp only [lrun, execB, li, addI, subI, ldI, stI, emitW, push, upd_apply, Nat.reduceEqDiff,
    ↓reduceIte])

/-- Resolve `if` on linear address (in)equalities. -/
macro "ifs" : tactic => `(tactic| simp (disch := omega) only [if_pos, if_neg])

theorem jmp_case {c : Ctx} {W : List Item} {done : List Nat} {st : MSt} {a b : Nat}
    (hg : Good c W done st) (hv : Valid c W) (he : done ++ [7, a, b, 0] ++ outW W = c.tot)
    (h11 : st.regs 11 = a) (h13 : st.regs 13 = b) : Runs cJmp st (Post c (1 + wtW W)) := by
  apply Runs.lf rfl
  have hl := congrArg List.length he
  simp only [List.length_append, List.length_cons, List.length_nil] at hl
  refine ⟨W, done ++ [7, a, b, 0], by omega, good_out hg (by simp only [List.length_cons, List.length_nil]; omega) ?_ ?_ ?_ ?_ ?_, hv,
    by simpa using he⟩
  all_goals simp only [cJmp]; lsimp
  all_goals try simp only [List.length_cons, List.length_nil]
  all_goals first
    | (intro x hx; ifs)
    | (simp only [At_cons, At_nil, and_true, upd_apply]; ifs; simp [h11, h13])
    | omega

/-- Lengths of the total output split around the current item. -/
theorem tot_len {c : Ctx} {done xs : List Nat} {W : List Item} (he : done ++ xs ++ outW W = c.tot) :
    done.length + xs.length + (outW W).length = c.tot.length := by
  have := congrArg List.length he; simp at this; omega

theorem basic_case {c : Ctx} {W : List Item} {done : List Nat} {st : MSt} {a : Nat} {b : Basic}
    (hg : Good c W done st) (hv : Valid c W)
    (hva : At c.M a (ser (.basic b)) ∧ c.Bb ≤ a ∧ a + (ser (.basic b)).length ≤ c.SB)
    (he : done ++ assemble (compile (.basic b)) ++ outW W = c.tot) (h11 : st.regs 11 = a) :
    Runs cBasic st (Post c (1 + wtW W)) := by
  have hl := tot_len he
  have hin := good_read hg hva
  simp only [ser, At_cons] at hin
  simp only [compile, assemble, List.flatMap_cons, List.flatMap_nil, List.append_nil] at he hl
  rw [encode_basic_length] at hl
  simp only [ser, List.length_cons, encode_basic_length] at hva
  obtain ⟨g10, g8, gs, gM, g9, go, gt, gB, gd⟩ := hg
  apply Runs.seq; apply Runs.lf rfl
  apply copy_spec (encode (.basic b))
  · lsimp; rw [h11]; exact hin.2
  · lsimp; rw [encode_basic_length]
  · lsimp; rw [encode_basic_length]; omega
  · intro st' h1 h9 hat hm hR
    simp only [lrun, execB, li, addI, upd_apply, Nat.reduceEqDiff, ↓reduceIte] at h1 h9 hat hm hR
    refine ⟨W, done ++ encode (.basic b), by omega,
      good_out ⟨g10, g8, gs, gM, g9, go, gt, gB, gd⟩ (by rw [encode_basic_length]; omega) (hR 8 (by decide) (by decide)
        (by decide) (by decide) (by decide)) (hR 10 (by decide) (by decide) (by decide) (by decide)
        (by decide)) h9 hat hm, hv, by simpa using he⟩

theorem asm_case {c : Ctx} {W : List Item} {done : List Nat} {st : MSt} {a : Nat} {D : List Instr}
    (hg : Good c W done st) (hv : Valid c W)
    (hva : At c.M a (ser (.asm D)) ∧ c.Bb ≤ a ∧ a + (ser (.asm D)).length ≤ c.SB)
    (he : done ++ assemble (compile (.asm D)) ++ outW W = c.tot) (h11 : st.regs 11 = a) :
    Runs cAsm st (Post c (1 + wtW W)) := by
  have hl := tot_len he
  have hin := good_read hg hva
  simp only [ser, At_cons] at hin
  simp only [compile] at he hl
  rw [assemble_length] at hl
  simp only [ser, List.length_cons, assemble_length] at hva
  obtain ⟨g10, g8, gs, gM, g9, go, gt, gB, gd⟩ := hg
  apply Runs.seq; apply Runs.lf rfl
  apply copy_spec (assemble D)
  · lsimp; rw [h11]; exact At_eq hin.2.2 (by omega)
  · lsimp; rw [h11, hin.2.1, assemble_length]; omega
  · lsimp; rw [assemble_length]; omega
  · intro st' h1 h9 hat hm hR
    simp only [lrun, execB, li, addI, ldI, upd_apply, Nat.reduceEqDiff, ↓reduceIte] at h1 h9 hat hm hR
    refine ⟨W, done ++ assemble D, by omega,
      good_out ⟨g10, g8, gs, gM, g9, go, gt, gB, gd⟩ (by rw [assemble_length]; omega)
        (hR 8 (by decide) (by decide) (by decide) (by decide) (by decide))
        (hR 10 (by decide) (by decide) (by decide) (by decide) (by decide)) h9 hat hm, hv,
      by simpa using he⟩

theorem push_facts (k ra rb : Nat) (st : MSt) (h5a : ra ≠ 5) (h6a : ra ≠ 6) (h8a : ra ≠ 8)
    (h5b : rb ≠ 5) (h6b : rb ≠ 6) (h8b : rb ≠ 8) :
    (lrun (push k ra rb) st).regs 8 = st.regs 8 + 3 ∧
    At (lrun (push k ra rb) st).mem (st.regs 8) [k, st.regs ra, st.regs rb] ∧
    (∀ x, x < st.regs 8 ∨ st.regs 8 + 3 ≤ x → (lrun (push k ra rb) st).mem x = st.mem x) ∧
    (∀ r, r ≠ 5 → r ≠ 6 → r ≠ 8 → (lrun (push k ra rb) st).regs r = st.regs r) := by
  lsimp
  simp only [h5a, h6a, h8a, h5b, h6b, h8b,
    ↓reduceIte]
  refine ⟨trivial, ?_, fun x hx => by ifs, fun r h5 h6 h8 => by simp [h5, h6, h8]⟩
  simp only [At_cons, At_nil, and_true, upd_apply]; ifs; simp

theorem good_push' {c : Ctx} {W : List Item} {done : List Nat} {st : MSt} (it : Item)
    (k ra rb : Nat) (hg : Good c W done st) (h5a : ra ≠ 5) (h6a : ra ≠ 6) (h8a : ra ≠ 8)
    (h5b : rb ≠ 5) (h6b : rb ≠ 6) (h8b : rb ≠ 8) (henc : it.enc = [k, st.regs ra, st.regs rb]) :
    Good c (it :: W) done (lrun (push k ra rb) st) ∧
    ∀ r, r ≠ 5 → r ≠ 6 → r ≠ 8 → (lrun (push k ra rb) st).regs r = st.regs r := by
  obtain ⟨p8, pat, pm, pr⟩ := push_facts k ra rb st h5a h6a h8a h5b h6b h8b
  exact ⟨good_push it hg p8 (pr 10 (by decide) (by decide) (by decide))
    (pr 9 (by decide) (by decide) (by decide)) (henc ▸ pat) pm, pr⟩

@[simp] theorem assemble_append' (A B : List Instr) :
    assemble (A ++ B) = assemble A ++ assemble B := by simp [assemble]

/-- Push step in continuation style. -/
theorem push_k {c : Ctx} {W : List Item} {done : List Nat} {st : MSt} (it : Item)
    {k ra rb : Nat} {rest : Stmt} {Q : MSt → Prop} (hg : Good c W done st)
    (h5a : ra ≠ 5) (h6a : ra ≠ 6) (h8a : ra ≠ 8) (h5b : rb ≠ 5) (h6b : rb ≠ 6) (h8b : rb ≠ 8)
    (henc : it.enc = [k, st.regs ra, st.regs rb])
    (hk : ∀ st', Good c (it :: W) done st' →
      (∀ r, r ≠ 5 → r ≠ 6 → r ≠ 8 → st'.regs r = st.regs r) → Runs rest st' Q) :
    Runs (push k ra rb ⨾ rest) st Q := by
  apply Runs.seq; apply Runs.lf rfl
  obtain ⟨g, r⟩ := good_push' it k ra rb hg h5a h6a h8a h5b h6b h8b henc
  exact hk _ g r

theorem push_last {c : Ctx} {W : List Item} {done : List Nat} {st : MSt} (it : Item)
    {k ra rb : Nat} {Q : MSt → Prop} (hg : Good c W done st)
    (h5a : ra ≠ 5) (h6a : ra ≠ 6) (h8a : ra ≠ 8) (h5b : rb ≠ 5) (h6b : rb ≠ 6) (h8b : rb ≠ 8)
    (henc : it.enc = [k, st.regs ra, st.regs rb])
    (hk : ∀ st', Good c (it :: W) done st' →
      (∀ r, r ≠ 5 → r ≠ 6 → r ≠ 8 → st'.regs r = st.regs r) → Q st') :
    Runs (push k ra rb) st Q := by
  apply Runs.lf rfl
  obtain ⟨g, r⟩ := good_push' it k ra rb hg h5a h6a h8a h5b h6b h8b henc
  exact hk _ g r

theorem seq_case {c : Ctx} {W : List Item} {done : List Nat} {st : MSt} {a : Nat} {s t : Stmt}
    (hg : Good c W done st) (hv : Valid c W)
    (hva : At c.M a (ser (.seq s t)) ∧ c.Bb ≤ a ∧ a + (ser (.seq s t)).length ≤ c.SB)
    (he : done ++ assemble (compile (.seq s t)) ++ outW W = c.tot) (h11 : st.regs 11 = a) :
    Runs cSeq st (Post c (sz (.seq s t) + wtW W)) := by
  have hin := good_read hg hva
  obtain ⟨hM, hb1, hb2⟩ := hva
  simp only [ser, At_cons, At_append, List.length_cons, List.length_append] at hin hM hb2
  apply Runs.seq; apply Runs.lf rfl
  apply Runs.seq; apply scan_spec s
  · lsimp; rw [h11]; exact hin.1.2
  intro st1 h1 h2 hm hR
  simp only [lrun, execB, li, addI, upd_apply, Nat.reduceEqDiff, ↓reduceIte] at h1 hm hR
  have g1 := good_same (st' := st1) hg hm (hR 8 (by decide)) (hR 9 (by decide)) (hR 10 (by decide))
  refine push_k (.comp (st1.regs 1) t) g1 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) rfl fun st2 g2 r2 => ?_
  apply Runs.seq; apply Runs.lf rfl
  apply Runs.seq; apply Runs.lf rfl
  refine push_last (.comp (a + 1) s) (by lsimp; exact g2) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by lsimp; simp [Item.enc, r2 11 (by decide) (by decide)
      (by decide), hR 11 (by decide), h11]) fun st3 g3 _ => ?_
  refine ⟨_, done, ?_, g3, ?_, ?_⟩
  · simp [Item.wt, sz]; omega
  · intro a' s' hmem
    simp only [List.mem_cons, Item.comp.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | hmem
    · exact ⟨hM.1.2, by omega, by omega⟩
    · rw [h1, h11]; exact ⟨At_eq hM.2 (by omega), by omega, by omega⟩
    · exact hv _ _ hmem
  · simpa [compile, assemble_append', List.append_assoc, Item.out] using he

end FormLang.SelfHost.Stage1
