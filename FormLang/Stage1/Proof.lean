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
  simp only [lrun, execB, li, addI, subI, ldI, stI, emitW, push, pop, upd_apply, Nat.reduceEqDiff,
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

@[simp] theorem encode_bz' (r n : Nat) : encode (.bz r ((n : Int) + 2)) = [6, r, 0, n + 2] := by
  simp only [encode, encInt]; rw [if_pos (by omega)]; simp; omega
@[simp] theorem encode_jmp_pos (n : Nat) : encode (.jmp ((n : Int) + 1)) = [7, 0, n + 1, 0] := by
  simp only [encode, encInt]; rw [if_pos (by omega)]; simp
@[simp] theorem encode_jmp_neg (n : Nat) : encode (.jmp (-((n : Int) + 1))) = [7, 1, n + 1, 0] := by
  simp only [encode, encInt]; rw [if_neg (by omega)]; simp

theorem ifz_case {c : Ctx} {W : List Item} {done : List Nat} {st : MSt} {a r : Nat} {s t : Stmt}
    (hg : Good c W done st) (hv : Valid c W)
    (hva : At c.M a (ser (.ifz r s t)) ∧ c.Bb ≤ a ∧ a + (ser (.ifz r s t)).length ≤ c.SB)
    (he : done ++ assemble (compile (.ifz r s t)) ++ outW W = c.tot) (h11 : st.regs 11 = a) :
    Runs cIfz st (Post c (sz (.ifz r s t) + wtW W)) := by
  have hin := good_read hg hva
  obtain ⟨hM, hb1, hb2⟩ := hva
  simp only [ser, At_cons, At_append, List.length_cons, List.length_append] at hin hM hb2
  obtain ⟨⟨-, hr, hs⟩, ht⟩ := hin
  obtain ⟨g10, g8, gs, gM, g9, go, gt, gB, gd⟩ := hg
  have hl := tot_len he
  simp only [compile, assemble_append', List.length_append, assemble_length, List.length_cons,
    List.length_nil] at hl
  apply Runs.seq; apply Runs.lf rfl
  apply Runs.seq; apply scan_spec s
  · lsimp; rw [h11]; exact hs
  intro st1 h1 h2 hm1 hR1
  apply Runs.seq; apply Runs.lf rfl
  apply Runs.seq; apply scan_spec t
  · lsimp; rw [h1]; lsimp; rw [hm1, h11]; exact At_eq ht (by omega)
  intro st2 h1' h2' hm2 hR2
  simp only [lrun, execB, li, addI, ldI, upd_apply, Nat.reduceEqDiff, ↓reduceIte] at h1 hm1 hR1 h1' hm2 hR2
  iterate 8 (apply Runs.seq; apply Runs.lf rfl)
  have e9 := hR2 9 (by decide); have e8 := hR2 8 (by decide); have e10 := hR2 10 (by decide)
  have f9 := hR1 9 (by decide); have f8 := hR1 8 (by decide); have f10 := hR1 10 (by decide)
  have e13 := hR2 13 (by decide); have f13 := hR1 13 (by decide)
  have e14 := hR2 14 (by decide); have f14 := hR1 14 (by decide)
  have e15 := hR2 15 (by decide); have e16 := hR2 16 (by decide)
  simp only [Nat.reduceEqDiff, ↓reduceIte, h11] at e9 e8 e10 f9 f8 f10 e13 f13 e14 f14 e15 e16
  have g2 : Good c W done st2 :=
    ⟨by omega, by omega, hm2 ▸ hm1 ▸ gs, hm2 ▸ hm1 ▸ gM, by omega, hm2 ▸ hm1 ▸ go, gt, gB, gd⟩
  have hrv : st.mem (a + 1) = r := hr
  refine push_k (.comp (a + 2) s) (good_out (xs := encode (.bz r ((compile t).length + 2))) g2
    ?_ ?_ ?_ ?_ ?_ ?_) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    ?_ fun st3 g3 r3 => ?_
  all_goals try simp only [encode_bz', List.length_cons, List.length_nil]
  rotate_right
  · iterate 3 (apply Runs.seq; apply Runs.lf rfl)
    have r15 := r3 15 (by decide) (by decide) (by decide)
    have r16 := r3 16 (by decide) (by decide) (by decide)
    simp only [lrun, execB, li, addI, subI, ldI, stI, emitW, push, pop, upd_apply, Nat.reduceEqDiff,
      ↓reduceIte] at r15 r16
    refine push_k (.jmp 0 ((compile s).length + 1))
      (good_same g3 (by lsimp) (by lsimp) (by lsimp) (by lsimp)) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by lsimp; simp [Item.enc, r15, e15, h2])
      fun st4 g4 r4 => ?_
    refine push_last (.comp (a + ((ser s).length + 1 + 1)) t) g4 (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) ?_ fun st5 g5 _ => ?_
    · rw [r4 16 (by decide) (by decide) (by decide)]; lsimp
      simp only [Item.enc, r16, e16, h1, h11]; simp only [List.cons.injEq, and_true, true_and, and_self]; omega
    refine ⟨_, _, ?_, g5, ?_, ?_⟩
    · simp [Item.wt, sz]; omega
    · intro a' s' hmem
      simp only [List.mem_cons, Item.comp.injEq, reduceCtorEq, false_or] at hmem
      rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | hmem
      · exact ⟨hM.2, by omega, by omega⟩
      · exact ⟨hM.1.2.2, by omega, by omega⟩
      · exact hv _ _ hmem
    · simpa [compile, List.append_assoc, Item.out, assemble] using he
  all_goals first
    | omega
    | (lsimp; done)
    | (lsimp; omega)
    | (intro x hx; lsimp; ifs)
    | (simp only [At_cons, At_nil, and_true]; lsimp; ifs; simp [e13, f13, hrv, h2', g9, g2.2.2.2.2.1])
    | (lsimp; simp [Item.enc, e14, f14])

theorem while_case {c : Ctx} {W : List Item} {done : List Nat} {st : MSt} {a r : Nat} {s : Stmt}
    (hg : Good c W done st) (hv : Valid c W)
    (hva : At c.M a (ser (.whilenz r s)) ∧ c.Bb ≤ a ∧ a + (ser (.whilenz r s)).length ≤ c.SB)
    (he : done ++ assemble (compile (.whilenz r s)) ++ outW W = c.tot) (h11 : st.regs 11 = a) :
    Runs cWhile st (Post c (sz (.whilenz r s) + wtW W)) := by
  have hin := good_read hg hva
  obtain ⟨hM, hb1, hb2⟩ := hva
  simp only [ser, At_cons, List.length_cons] at hin hM hb2
  obtain ⟨-, hr, hs⟩ := hin
  obtain ⟨g10, g8, gs, gM, g9, go, gt, gB, gd⟩ := hg
  have hl := tot_len he
  simp only [compile, assemble_append', List.length_append, assemble_length, List.length_cons,
    List.length_nil] at hl
  apply Runs.seq; apply Runs.lf rfl
  apply Runs.seq; apply scan_spec s
  · lsimp; rw [h11]; exact hs
  intro st1 h1 h2 hm1 hR1
  simp only [lrun, execB, li, addI, ldI, upd_apply, Nat.reduceEqDiff, ↓reduceIte] at h1 hm1 hR1
  iterate 11 (apply Runs.seq; apply Runs.lf rfl)
  have f9 := hR1 9 (by decide); have f8 := hR1 8 (by decide); have f10 := hR1 10 (by decide)
  have f13 := hR1 13 (by decide); have f14 := hR1 14 (by decide)
  simp only [Nat.reduceEqDiff, ↓reduceIte, h11] at f9 f8 f10 f13 f14
  have g1 : Good c W done st1 :=
    ⟨by omega, by omega, hm1 ▸ gs, hm1 ▸ gM, by omega, hm1 ▸ go, gt, gB, gd⟩
  have hrv : st.mem (a + 1) = r := hr
  refine push_k (.jmp 1 ((compile s).length + 1))
    (good_out (xs := encode (.bz r ((compile s).length + 2))) g1
    ?_ ?_ ?_ ?_ ?_ ?_) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    ?_ fun st3 g3 r3 => ?_
  all_goals try simp only [encode_bz', List.length_cons, List.length_nil]
  rotate_right
  · refine push_last (.comp (a + 2) s) g3 (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) ?_ fun st5 g5 _ => ?_
    · rw [r3 14 (by decide) (by decide) (by decide)]; lsimp
      simp only [Item.enc, f14]
    refine ⟨_, _, ?_, g5, ?_, ?_⟩
    · simp [Item.wt, sz]; omega
    · intro a' s' hmem
      simp only [List.mem_cons, Item.comp.injEq, reduceCtorEq, false_or] at hmem
      rcases hmem with ⟨rfl, rfl⟩ | hmem
      · exact ⟨hM.2.2, by omega, by omega⟩
      · exact hv _ _ hmem
    · simpa [compile, List.append_assoc, Item.out, assemble] using he
  all_goals first
    | omega
    | (lsimp; done)
    | (lsimp; omega)
    | (intro x hx; lsimp; ifs)
    | (simp only [At_cons, At_nil, and_true]; lsimp; ifs; simp [f13, hrv, h2, g9, g1.2.2.2.2.1])
    | (lsimp; simp [Item.enc, h2])

theorem comp_case {c : Ctx} {W : List Item} {done : List Nat} {st : MSt} {a : Nat} {s : Stmt}
    (hg : Good c W done st) (hv : Valid c W)
    (hva : At c.M a (ser s) ∧ c.Bb ≤ a ∧ a + (ser s).length ≤ c.SB)
    (he : done ++ assemble (compile s) ++ outW W = c.tot) (h11 : st.regs 11 = a) :
    Runs cComp st (Post c (sz s + wtW W)) := by
  have hin := good_read hg hva
  apply Runs.seq; apply Runs.lf rfl
  have g' := fun {st' : MSt} (hm : st'.mem = st.mem) (h8 : st'.regs 8 = st.regs 8)
    (h9 : st'.regs 9 = st.regs 9) (h10 : st'.regs 10 = st.regs 10) => good_same hg hm h8 h9 h10
  cases s with
  | basic b =>
    have t0 : st.mem a = 0 := hin 0 (by simp [ser])
    apply Runs.ifz _ (fun h => absurd (by lsimp; rw [h11, t0]) h)
    intro _; exact basic_case (g' rfl rfl rfl rfl) hv hva he (by lsimp; exact h11)
  | seq s t =>
    have t0 : st.mem a = 1 := hin 0 (by simp [ser])
    apply Runs.ifz (fun h => absurd h (by lsimp; rw [h11, t0]; decide)); intro _
    apply Runs.seq; apply Runs.lf rfl
    apply Runs.seq; apply Runs.lf rfl
    apply Runs.ifz _ (fun h => absurd (by lsimp; rw [h11, t0]) h); intro _
    exact seq_case (g' rfl rfl rfl rfl) hv hva he (by lsimp; exact h11)
  | ifz r s t =>
    have t0 : st.mem a = 2 := hin 0 (by simp [ser])
    apply Runs.ifz (fun h => absurd h (by lsimp; rw [h11, t0]; decide)); intro _
    apply Runs.seq; apply Runs.lf rfl
    apply Runs.seq; apply Runs.lf rfl
    apply Runs.ifz (fun h => absurd h (by lsimp; rw [h11, t0]; decide)); intro _
    apply Runs.seq; apply Runs.lf rfl
    apply Runs.ifz _ (fun h => absurd (by lsimp; rw [h11, t0]) h); intro _
    exact ifz_case (g' rfl rfl rfl rfl) hv hva he (by lsimp; exact h11)
  | whilenz r s =>
    have t0 : st.mem a = 3 := hin 0 (by simp [ser])
    apply Runs.ifz (fun h => absurd h (by lsimp; rw [h11, t0]; decide)); intro _
    apply Runs.seq; apply Runs.lf rfl
    apply Runs.seq; apply Runs.lf rfl
    apply Runs.ifz (fun h => absurd h (by lsimp; rw [h11, t0]; decide)); intro _
    apply Runs.seq; apply Runs.lf rfl
    apply Runs.ifz (fun h => absurd h (by lsimp; rw [h11, t0]; decide)); intro _
    apply Runs.seq; apply Runs.lf rfl
    apply Runs.ifz _ (fun h => absurd (by lsimp; rw [h11, t0]) h); intro _
    exact while_case (g' rfl rfl rfl rfl) hv hva he (by lsimp; exact h11)
  | asm D =>
    have t0 : st.mem a = 4 := hin 0 (by simp [ser])
    apply Runs.ifz (fun h => absurd h (by lsimp; rw [h11, t0]; decide)); intro _
    apply Runs.seq; apply Runs.lf rfl
    apply Runs.seq; apply Runs.lf rfl
    apply Runs.ifz (fun h => absurd h (by lsimp; rw [h11, t0]; decide)); intro _
    apply Runs.seq; apply Runs.lf rfl
    apply Runs.ifz (fun h => absurd h (by lsimp; rw [h11, t0]; decide)); intro _
    apply Runs.seq; apply Runs.lf rfl
    apply Runs.ifz (fun h => absurd h (by lsimp; rw [h11, t0]; decide)); intro _
    exact asm_case (g' rfl rfl rfl rfl) hv hva he (by lsimp; exact h11)

/-- Main-loop invariant indexed by the remaining work measure. -/
def Inv (c : Ctx) (n : Nat) (st : MSt) : Prop :=
  ∃ W done, wtW W = n ∧ Good c W done st ∧ Valid c W ∧ done ++ outW W = c.tot ∧
    st.regs 19 = 3 * W.length

theorem main_step {c : Ctx} {n : Nat} {st : MSt} (hi : Inv c n st) (h19 : st.regs 19 ≠ 0) :
    Runs mainBody st fun st' => ∃ m < n, Inv c m st' := by
  obtain ⟨W, done, rfl, hg, hv, he, e19⟩ := hi
  cases W with
  | nil => simp at e19; exact absurd e19 h19
  | cons it W =>
  have ht := good_top hg
  apply Runs.seq; apply Runs.lf rfl
  have g1 : Good c W done (lrun pop st) :=
    good_pop hg (by lsimp) (by lsimp; have := hg.2.1; simp at this; omega) (by lsimp) (by lsimp)
  have hg8 := hg.2.1
  simp only [List.length_cons] at hg8
  have post : ∀ st', Post c (it.wt + wtW W) st' →
      Runs (subI 19 8 10) st' fun st'' => ∃ m < it.wt + wtW W, Inv c m st'' := by
    rintro st' ⟨W', d', hlt, hg', hv', he'⟩
    apply Runs.lf rfl
    refine ⟨wtW W', hlt, W', d', rfl, good_same hg' (by lsimp) (by lsimp) (by lsimp) (by lsimp),
      hv', he', ?_⟩
    lsimp; rw [hg'.2.1, hg'.1]; omega
  apply Runs.seq
  cases it with
  | comp a s =>
    simp only [Item.enc, At_cons, At_nil, and_true] at ht
    apply Runs.ifz _ (fun h => absurd (by lsimp; rw [← ht.1]; congr 1; omega) h); intro _
    refine (comp_case g1 (fun a s h => hv a s (List.mem_cons_of_mem _ h))
      (hv a s List.mem_cons_self) (by simpa [Item.out] using he) ?_).mono post
    lsimp; rw [← ht.2.1]; congr 1; omega
  | jmp a b =>
    simp only [Item.enc, At_cons, At_nil, and_true] at ht
    apply Runs.ifz (fun h => absurd h (by lsimp; rw [show st.regs 8 - 3 = c.SB + 3 * W.length by omega, ht.1]; decide)); intro _
    refine (jmp_case g1 (fun a s h => hv a s (List.mem_cons_of_mem _ h))
      (by simpa [Item.out] using he) ?_ ?_).mono post
    · lsimp; rw [← ht.2.1]; congr 1; omega
    · lsimp; rw [← ht.2.2]; congr 1; omega

theorem main_loop {c : Ctx} {n : Nat} {st : MSt} (hi : Inv c n st) :
    Runs (.whilenz 19 mainBody) st fun st' => At st'.mem OUT c.tot := by
  refine Runs.loop (Inv c) _ ?_ (fun n st hi h => main_step hi h) n st hi
  rintro n st ⟨W, done, -, hg, -, he, e19⟩ h0
  cases W with
  | cons => simp at e19; omega
  | nil => simp at he; exact he ▸ hg.2.2.2.2.2.1

/-- **Stage 1 meets the self-hosting obligation.** -/
theorem stage1_spec : CompilerSpec stage1 := by
  intro s st hin
  suffices h : Runs stage1 st fun st' => At st'.mem OUT (assemble (compile s)) by
    obtain ⟨st', c, e, q⟩ := h; exact ⟨st', c, e, q⟩
  apply Runs.seq; apply Runs.lf rfl
  apply Runs.seq; apply scan_spec s
  · lsimp; exact hin
  intro st1 h1 h2 hm1 _
  simp only [lrun, execB, li, upd_apply, Nat.reduceEqDiff, ↓reduceIte] at h1
  apply Runs.seq; apply Runs.lf rfl
  apply Runs.seq; apply copy_spec (ser s)
  · lsimp; rw [hm1]; exact hin
  · lsimp; omega
  · lsimp; omega
  intro st2 _ h9 hat hm2 hR2
  simp only [lrun, execB, li, addI, subI, upd_apply, Nat.reduceEqDiff, ↓reduceIte] at h9 hat hm2
  have e20 := hR2 20 (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [lrun, execB, li, addI, subI, upd_apply, Nat.reduceEqDiff, ↓reduceIte] at e20
  rw [h1, h2] at e20 h9 hat hm2
  apply Runs.seq; apply Runs.lf rfl
  apply main_loop (c := ⟨st2.mem, IN + (ser s).length + OUT + 4 * (compile s).length,
    IN + (ser s).length + OUT + 4 * (compile s).length + (ser s).length,
    assemble (compile s)⟩) (n := sz s)
  refine ⟨[.comp (IN + (ser s).length + OUT + 4 * (compile s).length) s], [], by simp [wtW, Item.wt],
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, by simp [Item.out], ?_⟩
  all_goals try dsimp only
  all_goals first
    | ((try lsimp); (try simp only [List.length_cons, List.length_nil]); omega)
    | (simp only [stk_cons, stk_nil, List.nil_append, Item.enc, At_cons, At_nil, and_true]; lsimp; ifs; simp; omega)
    | (intro x hx1 hx2; lsimp; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)])
    | (simp [At]; done)
    | (rw [assemble_length]; omega)
    | (intro a s2 h; simp only [List.mem_singleton, Item.comp.injEq] at h
       obtain ⟨rfl, rfl⟩ := h; dsimp only; exact ⟨At_eq hat (by omega), by omega, by omega⟩)

end FormLang.SelfHost.Stage1
