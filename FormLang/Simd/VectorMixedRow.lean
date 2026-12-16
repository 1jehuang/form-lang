import FormLang.Simd.VectorMixedFetch
import FormLang.Simd.VectorMixedScalar

/-!
# One mixed row from an actual compact fetch

The only special entry is PC zero. The first row installs `Ready` and
no dynamic branch can revisit it. Every successful step consumes at least
one instruction, including self jumps. No totality or safety assumption on
unexecuted rows, initial lane values or scalar arithmetic is needed.
-/
namespace FormLang.Simd.VectorMixed
open Relocation VectorPatch Backend.Rv64

variable {p : List Row} {rows : List (List Nat)} {raw code : List Nat} {i j : Nat}
  {e : Env} {s : Machine} {out : Source}

/-- Before setup the vector state, scratch and scalar homes are arbitrary.
At a positive boundary only the patch invariant needs to hold. -/
def Entry (e : Env) (i : Nat) (s : Machine) : Prop :=
  if i = 0 then e.writableVS = true ∧ e.e64m2 = true ∧ 128 ≤ s.cfg.vlen ∧
    s.rd 3 = BitVec.ofNat 64 GP_VA
  else Ready s

theorem entry_body (pos : 0 < i) : Entry e i s ↔ Ready s := by
  rw [Entry, ite_eq_right (by omega)]

theorem Path.positive {α : Type} {f : Nat → α → Option (Nat × α)} {x y : α} {k : Nat}
    (path : Path f i x j y k) (lt : i < j) : 0 < k := by
  cases path with
  | refl => omega
  | step => omega

/-- Test the *current* home. Taken and fall-through branches, backward
jumps, self jumps and transfers to the terminal share the same proof. -/
theorem control (e : Env) (s : Machine) {edge : Edge} {m q : Nat}
    (src : p[i]? = some (.scalar (edge.instr m))) (delta : (i : Int) + signed edge.back q = j)
    (word : fetch code (offset p i) = some (.rv (edge.native ((offset p j : Int) - offset p i)))) :
    ∃ k, (k = j ∨ k = i+1) ∧ executeRow i (observe s) (.scalar (edge.instr q)) = some (k, observe s) ∧
      native e code (offset p i) s = some (offset p k, s) := by
  have dst : (offset p i : Int) + ((offset p j : Int) - offset p i) = offset p j := by omega
  have fall : offset p (i+1) = offset p i + 1 := by
    rw [offset_succ src]; cases edge <;> rfl
  cases edge with
  | jump back =>
    refine ⟨j, .inl rfl, jump_to _ delta, ?_⟩
    rw [native, word, Option.bind_some]
    exact jump_to s dst
  | cond r =>
    have home := observe_reg s (r := r.val) (by omega)
    have zero : s.rd 0 = 0 := rfl
    by_cases test : s.rd (5+r.val) = 0
    · refine ⟨j, .inl rfl, ?_, ?_⟩
      · rw [Edge.instr, executeRow, home, ite_eq_left test]
        exact jump_to _ delta
      · rw [native, word, Edge.native, Option.bind_some, execute_beq, zero, ite_eq_left test]
        exact jump_to _ dst
    · refine ⟨i+1, .inr rfl, ?_, ?_⟩
      · rw [Edge.instr, executeRow, home, ite_eq_right test]
      · rw [native, word, Edge.native, Option.bind_some, execute_beq, zero, ite_eq_right test, fall]

theorem body_eq {v : Plan} {n : Nat} (valid : v.Valid n) (i : Nat) (s : Source) {op : Instr}
    (resolved : VectorPatch.resolve s.bank v = some op) :
    executeRow i s (.vector v) = (Simd.step s.vec op).map (fun t => (i+1, { s with vec := t })) := by
  cases v <;> first | contradiction | simp only [executeRow, resolved, Option.bind_eq_bind,
    Option.bind_some, Option.map_eq_bind]; rfl

private theorem body_path (e : Env) (payload : ScalarPayload p raw) (ready : Ready s)
    {n : Nat} {v : Plan} (src : p[i]? = some (.vector v)) (valid : v.Valid n)
    (act : executeRow i (observe s) (.vector v) = some (j, out)) :
    j = i+1 ∧ ∃ t k, 0 < k ∧ Path (native e (patched p raw)) (offset p i) s (offset p j) t k ∧
      Ready t ∧ observe t = out := by
  obtain ⟨op, resolved, _⟩ := resolve_valid valid s.bank
  rw [body_eq valid _ _ resolved] at act
  obtain ⟨u, step, eq⟩ := Option.map_eq_some_iff.mp act
  cases eq
  have done := execute_body e (offset p i) ready resolved
  change Simd.step s.vec op = some u at step
  rw [step, result] at done
  have groups : ∀ n, v = .init n → n ≤ 16 := by rintro m rfl; contradiction
  obtain ⟨k, path⟩ := patch_path payload src groups done
  refine ⟨rfl, _, k, path.positive (Nat.lt_add_of_pos_right v.width_pos), ?_, ready.finish v u, ?_⟩
  · rw [offset_succ src, Row.words, Plan.patch_length]; exact path
  · rw [observe, finish_vec, (finish_frame s v u).2.1]; rfl

/-- Non-stuttering simulation of one arbitrary fetched row. The target
always reaches a legal *positive* boundary with the whole observation,
including every other register and RAM word, preserved as specified. -/
theorem Program.step (h : Program p rows raw) (entry : Entry e i s)
    (act : source rows.flatten i (observe s) = some (j, out)) :
    0 < j ∧ j ≤ p.length ∧ ∃ t k, 0 < k ∧
      Path (native e (patched p raw)) (offset p i) s (offset p j) t k ∧ Ready t ∧ observe t = out := by
  have lt : i < p.length := by
    apply Nat.lt_of_not_ge
    intro ge
    rw [source, fetch_end h.compacted ge] at act; contradiction
  obtain ⟨row, fetched, site⟩ := h.site lt
  rw [source, fetched, Option.bind_some] at act
  cases site with
  | @setup n initial src bound =>
    subst i
    change some (0+1, (observe s).clear n) = some (j, out) at act
    cases act
    rw [Entry, ite_eq_left rfl] at entry
    obtain ⟨can, supported, vl, gp⟩ := entry
    obtain ⟨k, path⟩ := patch_path h.scalar src (h.typed.groups src)
      (execute_init can supported vl bound _)
    refine ⟨Nat.zero_lt_one, lt, initialized s n, k, path.positive (by omega), ?_,
      initialized_ready n vl gp, ?_⟩
    · rw [offset_succ src, Row.words, Plan.patch_length]; exact path
    · rw [observe, (initialized_frame s n).1]; rfl
  | vector pos src valid =>
    obtain ⟨rfl, result⟩ := body_path e h.scalar ((entry_body pos).mp entry) src valid act
    exact ⟨Nat.zero_lt_succ _, lt, result⟩
  | basic pos src =>
    rw [executeRow] at act
    obtain ⟨u, exec, eq⟩ := Option.map_eq_some_iff.mp act
    cases eq
    obtain ⟨xs, lower, span⟩ := scalar_chunk h.scalar src
    obtain ⟨nonempty, t, path, ready, same⟩ := basic_path e ((entry_body pos).mp entry) lower span exec
    refine ⟨Nat.zero_lt_succ _, lt, t, xs.length, nonempty, ?_, ready, same⟩
    rw [offset_succ src, Row.words, ← lowerI_len lower]; exact path
  | control pos src first last _ delta word =>
    obtain ⟨k, dest, run, next⟩ := control e s src delta word
    rw [run] at act
    cases act
    exact ⟨by omega, by omega, s, 1, Nat.zero_lt_one, .step next .refl, (entry_body pos).mp entry, rfl⟩

end FormLang.Simd.VectorMixed
