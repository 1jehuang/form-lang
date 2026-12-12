import FormLang.Sys.Core

/-!
Bounded, serialized word IPC. r0 = base, r1 = capacity, r2 = send word.
r3 = success (1/0), r4 = received word on success. Scratch r5, r16..25.
Words at base: count, head, tail, then capacity slots. Zero the three header
words to initialize. Keep capacity fixed and positive. The caller owns this
region and serializes access. For RV64 keep the whole region byte-addressable
without overflow. All addresses in Sys are word indices.

Example: r0=100, r1=3, words 100..105 = [2,1,0,0,41,42]. Send r2=43
produces [3,1,1,43,41,42]. Another send fails. Three receives return
41,42,43 (head wraps), then receive fails without changing memory.
-/
namespace FormLang.Sys.KPipe
open Isa

private def checkSend : Sys Unit := do
  setImm (arg 3) 0
  let n ← load (arg 0)
  setSub (arg 5) (arg 1) n

private def checkRecv : Sys Unit := do
  setImm (arg 3) 0
  let _ ← load (arg 0)

private def transfer (sending : Bool) : Sys Unit := do
  let off ← imm (if sending then 2 else 1)
  let ptr ← add (arg 0) off
  let idx ← load ptr
  let slots ← add (arg 0) (← imm 3)
  let addr ← add slots idx
  if sending then store addr (arg 2) else emit (.basic (.ld 4 addr.reg))
  let one ← imm 1
  let nextIdx ← add idx one
  let _ ← sub (arg 1) nextIdx

private def finish (sending : Bool) : Sys Unit := do
  store (arg 18) (arg 24)
  if sending then setAdd (arg 16) (arg 16) (arg 23)
  else setSub (arg 16) (arg 16) (arg 23)
  store (arg 0) (arg 16)
  setImm (arg 3) 1

private def accept (sending : Bool) : Sys Unit := do
  transfer sending
  ifZero (arg 25) (setImm (arg 24) 0) (pure ())
  emit (gen (finish sending))

/-- Fixed-register entry points, including when sequenced in a larger Sys program.
Do not keep live temporaries in the clobber set across either call. -/
def send : Sys Unit := emit (gen (do
  checkSend
  ifZero (arg 5) (pure ()) (accept true)))

def receive : Sys Unit := emit (gen (do
  checkRecv
  ifZero (arg 16) (pure ()) (accept false)))

private def wrap : Stmt := .ifz 25 (.basic (.li 24 0)) (.asm [])
private def body (b : Bool) : Stmt :=
  .seq (.seq (gen (transfer b) 17) wrap) (gen (finish b))

theorem send_code : gen send = .seq (gen checkSend) (.ifz 5 (.asm []) (body true)) := rfl
theorem receive_code : gen receive = .seq (gen checkRecv) (.ifz 16 (.asm []) (body false)) := rfl

/-- A valid cursor plus at most one lap. -/
def pos (c h k : Nat) := if h + k < c then h + k else h + k - c

/-- The wrapping path replaces the jump with a clear. -/
def okCost (sending : Bool) (c i : Nat) : Cost Res :=
  mk (if sending then 21 else 20) (if sending then 2 else 3)
    (if sending then 3 else 2) (if i + 1 < c then 4 else 3)

private def wrapCost (d : Nat) : Cost Res := mk 2 0 0 (if d = 0 then 1 else 2)

private theorem wrap_run (s : MSt) :
    ∃ t, Eval wrap s t (wrapCost (s.regs 25)) ∧ t.mem = s.mem ∧
      t.regs 24 = (if s.regs 25 = 0 then 0 else s.regs 24) ∧
      ∀ r, r ≠ 24 → t.regs r = s.regs r := by
  by_cases h : s.regs 25 = 0
  · refine ⟨execB (.li 24 0) s, ?_, rfl, by simp [execB, upd, h], ?_⟩
    · rw [wrapCost, ite_eq_left h, show mk 2 0 0 1 = brC + bcost (.li 24 0) by apply cost_ext <;> rfl]
      exact .ifz_z h .basic
    · intro r hr; simp [execB, upd, hr]
  · refine ⟨s, ?_, rfl, by simp [h], fun _ _ => rfl⟩
    rw [wrapCost, ite_eq_right h, show mk 2 0 0 2 = brC + 0 + brC by apply cost_ext <;> rfl]
    exact .ifz_nz h (.asm .refl)

private theorem accept_run (b : Bool) (s : MSt) :
    let p := srun (gen (transfer b) 17) s
    ∃ t, Eval (body b) s t (scost (gen (transfer b) 17) + wrapCost (p.regs 25) +
        scost (gen (finish b))) ∧ t.regs 3 = 1 ∧ t.regs 4 = p.regs 4 ∧
      t.regs 0 = p.regs 0 ∧ t.regs 1 = p.regs 1 ∧
      t.mem = upd (upd p.mem (p.regs 18) (if p.regs 25 = 0 then 0 else p.regs 24))
        (p.regs 0) (if b then p.regs 16 + p.regs 23 else p.regs 16 - p.regs 23) := by
  intro p
  obtain ⟨q, he, hm, hi, hr⟩ := wrap_run p
  refine ⟨_, .seq (.seq (straight_eval _ (by cases b <;> rfl) s) he)
    (straight_eval _ (by cases b <;> rfl) q), ?_⟩
  have hf : gen (finish b) = .seq (.seq (.seq (.basic (.st 18 24))
      (.basic (if b then .add 16 16 23 else .sub 16 16 23))) (.basic (.st 0 16)))
      (.basic (.li 3 1)) := by cases b <;> rfl
  rw [hf]
  cases b <;> simp [srun, execB, upd,
    hm, hi, hr _ (by decide : 0 ≠ 24), hr _ (by decide : 1 ≠ 24), hr _ (by decide : 4 ≠ 24),
    hr _ (by decide : 18 ≠ 24), hr _ (by decide : 16 ≠ 24), hr _ (by decide : 23 ≠ 24)]

private theorem advance {c i : Nat} (hi : i < c) :
    (if c - (i + 1) = 0 then 0 else i + 1) = pos c i 1 := by
  unfold pos; split <;> split <;> omega

private theorem total (b : Bool) (c i : Nat) :
    scost (gen (if b then checkSend else checkRecv)) +
      (brC + (scost (gen (transfer b) 17) + wrapCost (c - (i + 1)) +
        scost (gen (finish b))) + brC) = okCost b c i := by
  unfold wrapCost okCost
  by_cases h : i + 1 < c
  · rw [ite_eq_left h, ite_eq_right (show c - (i+1) ≠ 0 by omega)]
    cases b <;> apply cost_ext <;> rfl
  · rw [ite_eq_right h, ite_eq_left (show c - (i+1) = 0 by omega)]
    cases b <;> apply cost_ext <;> rfl

/-- Exact send transition, including every untouched word. -/
theorem send_ok (s : MSt) (hn : s.mem (s.regs 0) < s.regs 1)
    (hi : s.mem (s.regs 0 + 2) < s.regs 1) :
    let a := s.regs 0
    let i := s.mem (a + 2)
    ∃ t, Eval (gen send) s t (okCost true (s.regs 1) i) ∧ t.regs 3 = 1 ∧
      t.regs 0 = a ∧ t.regs 1 = s.regs 1 ∧
      t.mem = upd (upd (upd s.mem (a + 3 + i) (s.regs 2)) (a + 2) (pos (s.regs 1) i 1))
        a (s.mem a + 1) := by
  intro a i
  let q := srun (gen checkSend) s
  have h : q.regs 5 ≠ 0 := by change s.regs 1 - s.mem a ≠ 0; unfold a; omega
  obtain ⟨t, he, h3, -, h0, h1, hm⟩ := accept_run true q
  refine ⟨t, ?_, h3, h0, h1, ?_⟩
  · rw [send_code, ← total]
    exact .seq (straight_eval _ rfl s) (.ifz_nz h he)
  · rw [← advance hi]; exact hm

/-- Receive consumes exactly one word. Slots are not scrubbed. -/
theorem receive_ok (s : MSt) (hn : s.mem (s.regs 0) ≠ 0)
    (hi : s.mem (s.regs 0 + 1) < s.regs 1) :
    let a := s.regs 0
    let i := s.mem (a + 1)
    ∃ t, Eval (gen receive) s t (okCost false (s.regs 1) i) ∧ t.regs 3 = 1 ∧
      t.regs 4 = s.mem (a + 3 + i) ∧ t.regs 0 = a ∧ t.regs 1 = s.regs 1 ∧
      t.mem = upd (upd s.mem (a + 1) (pos (s.regs 1) i 1)) a (s.mem a - 1) := by
  intro a i
  let q := srun (gen checkRecv) s
  have h : q.regs 16 ≠ 0 := hn
  obtain ⟨t, he, h3, h4, h0, h1, hm⟩ := accept_run false q
  refine ⟨t, ?_, h3, h4, h0, h1, ?_⟩
  · rw [receive_code, ← total]
    exact .seq (straight_eval _ rfl s) (.ifz_nz h he)
  · rw [← advance hi]; exact hm

theorem send_full (s : MSt) (hn : s.regs 1 ≤ s.mem (s.regs 0)) :
    ∃ t, Eval (gen send) s t (mk 4 1 0 1) ∧ t.regs 3 = 0 ∧ t.mem = s.mem ∧
      t.regs 0 = s.regs 0 ∧ t.regs 1 = s.regs 1 := by
  have h : (srun (gen checkSend) s).regs 5 = 0 := Nat.sub_eq_zero_of_le hn
  refine ⟨srun (gen checkSend) s, ?_, rfl, rfl, rfl, rfl⟩
  rw [send_code, show mk 4 1 0 1 = scost (gen checkSend) + (brC + 0) by apply cost_ext <;> rfl]
  exact .seq (straight_eval _ rfl s) (.ifz_z h (.asm .refl))

theorem receive_empty (s : MSt) (hn : s.mem (s.regs 0) = 0) :
    ∃ t, Eval (gen receive) s t (mk 3 1 0 1) ∧ t.regs 3 = 0 ∧ t.mem = s.mem ∧
      t.regs 0 = s.regs 0 ∧ t.regs 1 = s.regs 1 ∧ t.regs 4 = s.regs 4 := by
  have h : (srun (gen checkRecv) s).regs 16 = 0 := hn
  refine ⟨srun (gen checkRecv) s, ?_, rfl, rfl, rfl, rfl, rfl⟩
  rw [receive_code, show mk 3 1 0 1 = scost (gen checkRecv) + (brC + 0) by apply cost_ext <;> rfl]
  exact .seq (straight_eval _ rfl s) (.ifz_z h (.asm .refl))

/-! ## Refinement to a FIFO list and spatial isolation -/

private theorem bound {h c k : Nat} (hh : h < c) (hk : k ≤ c) : pos c h k < c := by
  unfold pos; split <;> omega

private theorem shift {h c k : Nat} (hh : h < c) (hk : k < c) :
    pos c (pos c h 1) k = pos c h (k+1) := by
  unfold pos; split <;> split <;> split <;> omega

private theorem push {h c k : Nat} (hh : h < c) (hk : k < c) :
    pos c (pos c h k) 1 = pos c h (k+1) := by
  unfold pos; split <;> split <;> split <;> omega

private theorem distinct {h c j k : Nat} (hj : j < k) (hk : k < c) :
    pos c h j ≠ pos c h k := by
  unfold pos; split <;> split <;> omega

/-- Only the live slots are constrained. The count distinguishes empty from full
when head and tail coincide. -/
structure Ring (m : Nat → Nat) (a c h : Nat) (xs : List Nat) : Prop where
  head_lt : h < c
  size_le : xs.length ≤ c
  count : m a = xs.length
  head : m (a+1) = h
  tail : m (a+2) = pos c h xs.length
  data : ∀ k (hk : k < xs.length), m (a+3 + pos c h k) = xs[k]

theorem init {m : Nat → Nat} {a c : Nat} (hc : 0 < c) (n : m a = 0)
    (h : m (a+1) = 0) (t : m (a+2) = 0) : Ring m a c 0 [] := by
  exact ⟨hc, Nat.zero_le _, n, h, by simp [pos, hc, t], by simp⟩

/-- All words outside the half-open interval [a,a+3+c) are preserved. -/
def Isolated (s t : MSt) (a c : Nat) : Prop :=
  ∀ j, j < a ∨ a + 3 + c ≤ j → t.mem j = s.mem j

theorem send_fifo {s : MSt} {h : Nat} {xs : List Nat}
    (r : Ring s.mem (s.regs 0) (s.regs 1) h xs) (space : xs.length < s.regs 1) :
    ∃ t, Eval (gen send) s t (okCost true (s.regs 1) (s.mem (s.regs 0+2))) ∧
      t.regs 3 = 1 ∧ t.regs 0 = s.regs 0 ∧ t.regs 1 = s.regs 1 ∧
      Ring t.mem (s.regs 0) (s.regs 1) h (xs ++ [s.regs 2]) ∧
      Isolated s t (s.regs 0) (s.regs 1) := by
  have hi := bound r.head_lt r.size_le
  obtain ⟨t, he, h3, h0, h1, hm⟩ := send_ok s (by rw [r.count]; exact space)
    (by rw [r.tail]; exact hi)
  rw [r.tail, r.count, push r.head_lt space] at hm
  refine ⟨t, he, h3, h0, h1, ?_, ?_⟩
  · rw [hm]
    refine ⟨r.head_lt, by simp; omega, by simp [upd], by simp [upd, r.head]; omega,
      by simp [upd], ?_⟩
    intro k hk
    simp only [List.length_append, List.length_singleton] at hk
    by_cases old : k < xs.length
    · rw [List.getElem_append_left old]
      simp [upd, distinct (h := h) old space, r.data k old]
      repeat' first | split | rfl | omega
    · have eq : k = xs.length := by omega
      subst k
      simp [upd]
      repeat' first | split | rfl | omega
  · intro j hj
    rw [hm]; simp only [upd]; repeat' first | split | rfl | omega

theorem receive_fifo {s : MSt} {h x : Nat} {xs : List Nat}
    (r : Ring s.mem (s.regs 0) (s.regs 1) h (x :: xs)) :
    ∃ t, Eval (gen receive) s t (okCost false (s.regs 1) h) ∧
      t.regs 3 = 1 ∧ t.regs 4 = x ∧ t.regs 0 = s.regs 0 ∧ t.regs 1 = s.regs 1 ∧
      Ring t.mem (s.regs 0) (s.regs 1) (pos (s.regs 1) h 1) xs ∧
      Isolated s t (s.regs 0) (s.regs 1) := by
  have hh := r.head_lt
  have hl : xs.length + 1 ≤ s.regs 1 := r.size_le
  obtain ⟨t, he, h3, h4, h0, h1, hm⟩ := receive_ok s (by simp [r.count])
    (by rw [r.head]; exact hh)
  rw [r.head] at he h4 hm
  rw [r.count] at hm
  have front := r.data 0 (by simp)
  simp [pos, hh] at front
  refine ⟨t, he, h3, h4.trans front, h0, h1, ?_, ?_⟩
  · rw [hm]
    refine ⟨bound hh (by omega), by omega, by simp [upd], by simp [upd], ?_, ?_⟩
    · simp [upd, r.tail, shift hh (show xs.length < s.regs 1 by omega)]
    · intro k hk
      rw [shift hh (by omega)]
      simp only [upd]
      split
      · omega
      split
      · omega
      exact r.data (k+1) (by simp [hk])
  · intro j hj
    rw [hm]; simp only [upd]; repeat' first | split | rfl | omega

end FormLang.Sys.KPipe
