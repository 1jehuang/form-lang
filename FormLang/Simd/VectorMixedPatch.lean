import FormLang.Simd.VectorMixedMachine

/-!
# From a forward patch scan to instruction fetch

At scan position `pc`, the next instruction to fetch is at `pc + skip`.
A skipped word costs no execution step. A taken branch sets this invariant
at the actual target. The proof also lifts breakpoint stops to a path ending
at the breakpoint instruction, before any delivery, not past that word.
-/
namespace FormLang.Simd.VectorMixed
open Relocation VectorPatch

variable {p : List Row} {raw code : List Nat} {i pc q : Nat} {e : Env} {s t : Machine}
  {v : Plan} {ops : List Op} {op : Op}

/-- Locations used only in the proof, never as an input to `native`. -/
def Located (code : List Nat) (pc : Nat) (ops : List Op) : Prop :=
  ∀ k op, ops[k]? = some op → fetch code (pc+k) = some op

private theorem Located.tail (h : Located code pc (op :: ops)) : Located code (pc+1) ops := by
  intro k x read
  rw [show pc+1+k = pc+(k+1) by omega]
  exact h (k+1) x read

theorem Located.take (h : Located code pc ops) (n : Nat) : Located code pc (ops.take n) := by
  intro k x read
  have lt := (List.getElem?_eq_some_iff.mp read).choose
  rw [List.length_take] at lt
  rw [List.getElem?_take_of_lt (by omega)] at read
  exact h k x read

theorem located_patch (payload : ScalarPayload p raw) (src : p[i]? = some (.vector v))
    (groups : ∀ n, v = .init n → n ≤ 16) :
    Located (patched p raw) (offset p i) (expansion v) := by
  intro k x read
  have decoded := decode_patch v groups
  have len : (expansion v).length = v.width := by
    simpa using (congrArg List.length decoded).symm
  have lt := (List.getElem?_eq_some_iff.mp read).choose
  rw [len] at lt
  rw [fetch, (payload.vector src lt).2]
  have word := congrArg (fun xs => xs[k]?) decoded
  simp only [List.getElem?_map, read, Option.map_some] at word
  cases slot : v.patch[k]? <;> rw [slot] at word <;> first | contradiction | exact Option.some.inj word

private def CursorOK (pc : Nat) (s : Machine) (op : Op) : Option Cursor → Prop
  | none => True
  | some (.next q skip _) => q = pc + 1 + skip
  | some (.ebreak q t) => q = pc ∧ s = t ∧ op = .ebreak

private theorem branch_ok (pc d : Nat) (s : Machine) (op : Op) :
    CursorOK pc s op (branch pc d s) := by
  unfold branch
  split
  · simp only [CursorOK]; omega
  · trivial

private theorem cursor_ok (e : Env) (pc : Nat) (s : Machine) (op : Op) :
    CursorOK pc s op (issue e pc s op) := by
  cases op with
  | rv r =>
    cases r <;> try first | exact True.intro | rfl
    rw [issue]; split
    · exact branch_ok ..
    · rfl
  | bltu | bgeu => rw [issue]; split <;> first | exact branch_ok .. | rfl
  | csrsStatus | vset4 => rw [issue]; split <;> first | rfl | trivial
  | ebreak => exact ⟨rfl, rfl, rfl⟩
  | unit64 store v a =>
    rw [issue]
    split
    · cases unit64 store v (s.rd a) s.vec <;> first | rfl | trivial
    · trivial
  | _ => rw [issue, vector]; split <;> first | rfl | trivial

private def Follows (e : Env) (code : List Nat) (pc : Nat) (s : Machine) : Option Cursor → Prop
  | none => True
  | some (.next q _ t) => ∃ k, Path (native e code) pc s q t k
  | some (.ebreak q t) => (∃ k, Path (native e code) pc s q t k) ∧ fetch code q = some .ebreak

private theorem Follows.prepend {out : Option Cursor} (step : native e code pc s = some (q, t))
    (h : Follows e code q t out) : Follows e code pc s out := by
  cases out with
  | none => trivial
  | some c =>
    cases c with
    | next => obtain ⟨k, path⟩ := h; exact ⟨_, .step step path⟩
    | ebreak => obtain ⟨⟨k, path⟩, stop⟩ := h; exact ⟨⟨_, .step step path⟩, stop⟩

private theorem follows_scan (e : Env) (here : Located code pc ops) (skip : Nat) (s : Machine) :
    Follows e code (pc+skip) s (scan e ops (some (.next (pc+skip) skip s))) := by
  induction ops generalizing pc skip s with
  | nil => exact ⟨0, .refl⟩
  | cons op ops ih =>
    cases skip with
    | succ k =>
      rw [scan_skip, show pc+(k+1) = pc+1+k by omega]
      exact ih here.tail k s
    | zero =>
      rw [Nat.add_zero, scan_cons]
      have head : fetch code pc = some op := here 0 op rfl
      have valid := cursor_ok e pc s op
      cases result : issue e pc s op with
      | none => rw [scan_none]; trivial
      | some c =>
        rw [result] at valid
        cases c with
        | ebreak q t =>
          obtain ⟨rfl, rfl, rfl⟩ := valid
          rw [scan_stop]; exact ⟨⟨0, .refl⟩, head⟩
        | next q k t =>
          change q = pc+1+k at valid
          subst q
          apply Follows.prepend _ (ih here.tail k t)
          rw [native, head, Option.bind_some, execute, result]

private theorem follows_patch (e : Env) (payload : ScalarPayload p raw)
    (src : p[i]? = some (.vector v)) (groups : ∀ n, v = .init n → n ≤ 16) (s : Machine) :
    Follows e (patched p raw) (offset p i) s (VectorPatch.run e v.patch (offset p i) s) := by
  rw [run_patch _ _ _ _ groups]
  exact follows_scan e (located_patch payload src groups) 0 s

theorem patch_path (payload : ScalarPayload p raw) (src : p[i]? = some (.vector v))
    (groups : ∀ n, v = .init n → n ≤ 16)
    (ok : VectorPatch.run e v.patch (offset p i) s = some (.next q 0 t)) :
    ∃ k, Path (native e (patched p raw)) (offset p i) s q t k := by
  have path := follows_patch e payload src groups s
  rw [ok] at path
  exact path

theorem patch_break (payload : ScalarPayload p raw) (src : p[i]? = some (.vector v))
    (groups : ∀ n, v = .init n → n ≤ 16)
    (stop : VectorPatch.run e v.patch (offset p i) s = some (.ebreak q t)) :
    (∃ k, Path (native e (patched p raw)) (offset p i) s q t k) ∧
      fetch (patched p raw) q = some .ebreak := by
  have path := follows_patch e payload src groups s
  rw [stop] at path
  exact path

/-- A prefix ending *on* `op`, with no normal successor in the projection.
For a RAM operation this makes no claim of rollback or a particular fault. -/
structure Stalled (e : Env) (code : List Nat) (pc : Nat) (s : Machine)
    (q : Nat) (t : Machine) (op : Op) : Prop where
  path : ∃ k, Path (native e code) pc s q t k
  instruction : fetch code q = some op
  stuck : native e code q t = none
  same : observe t = observe s

theorem setup_rejected (payload : ScalarPayload p raw) {n : Nat}
    (src : p[i]? = some (.vector (.init n))) (bound : n ≤ 16)
    (can : e.writableVS = true) (bad : e.e64m2 = false ∨ s.cfg.vlen < 128) :
    ∃ t, Stalled e (patched p raw) (offset p i) s (offset p i + 5) t .ebreak := by
  obtain ⟨path, last⟩ := patch_break payload src (by rintro m eq; cases eq; exact bound)
    (execute_init_rejected can bad bound _)
  refine ⟨_, path, last, by rw [native, last]; rfl, ?_⟩
  rw [observe, bank_setX _ _ _ (by decide)]
  rfl

theorem bad_guard (e : Env) (payload : ScalarPayload p raw) (h : Ready s)
    {store : Bool} {r : Reg} {a : Fin 27} (src : p[i]? = some (.vector (transferPlan store r a)))
    (bad : ¬ InBounds (s.bank a).toNat) :
    Stalled e (patched p raw) (offset p i) s (offset p i + 4) (tested s a) .ebreak := by
  obtain ⟨path, last⟩ := patch_break payload src (by cases store <;> simp [transferPlan])
    (transfer_ebreak e _ h.upper h.lower store r bad)
  refine ⟨path, last, by rw [native, last]; rfl, ?_⟩
  unfold tested
  split
  · rw [observe, bank_setX _ _ _ (by decide)]; rfl
  · rfl

theorem missing_word (e : Env) (payload : ScalarPayload p raw) (h : Ready s)
    {store : Bool} {r : Reg} {a : Fin 27} (src : p[i]? = some (.vector (transferPlan store r a)))
    (ok : InBounds (s.bank a).toNat) (missing : ¬ supplied s.vec.mem (s.bank a).toNat) :
    Stalled e (patched p raw) (offset p i) s (offset p i + 7) (s.setX 4 (effective (s.bank a)))
      (.unit64 store r 4) := by
  have words : Located (patched p raw) (offset p i) (transfer store r a) := by
    have hit := located_patch payload src (by cases store <;> simp [transferPlan])
    cases store <;> exact hit
  have path := follows_scan e (words.take 7) 0 s
  rw [Nat.add_zero, transfer_prefix _ _ h _ _ ok] at path
  have last := words 7 (.unit64 store r 4) rfl
  refine ⟨path, last, ?_, by rw [observe, bank_setX _ _ _ (by decide)]; rfl⟩
  have invalid : ¬ (access store r (s.bank a).toNat).Valid s.vec.mem := by
    rw [access_valid, mapped_iff]; exact fun both => missing both.2
  rw [native, last, Option.bind_some, execute, issue,
    ite_eq_left (show (s.setX 4 _).cfg.ready from h.cfg), rd_setX _ _ (by decide),
    unit64_step _ _ _ ok, show (s.setX 4 (effective (s.bank a))).vec = s.vec from rfl,
    step_eq_none.mpr invalid]
  rfl

end FormLang.Simd.VectorMixed
