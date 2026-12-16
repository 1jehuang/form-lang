import FormLang.Simd.VectorPatchTransfer

/-!
# Body correspondence, including aliasing and failure

`resolve` is operand resolution at entry to one vector row. It reads the
current scalar homes, which may have changed since any prior scalar row.
The resulting `Instr` is interpreted by the existing `Simd.step`. The
machine side fetches words, not resolved instructions. A sequence of
adjacent vector patches needs just one entry bank (`execute_block`).
-/
namespace FormLang.Simd.VectorPatch
open Relocation

def resolve (bank : Fin 27 → Word) : Plan → Option Instr
  | .init _ => none
  | .mov d a => some (.mov d a)
  | .complement d a => some (.not d a)
  | .splat d a => some (.splat d (bank a))
  | .load d a => some (.load d (bank a).toNat)
  | .store v a => some (.store (bank a).toNat v)
  | .bin op d a b => some (.bin op d a b)

/-- At body exit only the two transfers can have changed scalar scratch. -/
def finish (s : Machine) (v : Plan) (t : State) : Machine :=
  match v with
  | .load _ a | .store _ a => { s.setX 4 (effective (s.bank a)) with vec := t }
  | _ => { s with vec := t }

theorem finish_vec (s : Machine) (v : Plan) (t : State) : (finish s v t).vec = t := by
  cases v <;> rfl

theorem finish_frame (s : Machine) (v : Plan) (t : State) :
    (finish s v t).cfg = s.cfg ∧ (finish s v t).bank = s.bank ∧
    ∀ i, i ≠ 4 → (finish s v t).rd i = s.rd i := by
  cases v <;> first
    | exact ⟨rfl, rfl, fun _ _ => rfl⟩
    | exact ⟨rfl, bank_setX s 4 _ (by decide), fun i ne => rd_setX_ne s 4 i _ ne⟩

theorem Ready.finish {s : Machine} (h : Ready s) (v : Plan) (t : State) :
    Ready (VectorPatch.finish s v t) := by
  obtain ⟨cfg, _, rd⟩ := finish_frame s v t
  exact ⟨cfg.symm ▸ h.cfg, (rd 1 (by decide)).trans h.upper,
    (rd 2 (by decide)).trans h.lower, (rd 3 (by decide)).trans h.gp⟩

/-- Refine `Simd.step = none`: bad span stops at EBREAK, whereas missing
backing on a good span makes no claim about the hardware after the fault. -/
def rejection (pc : Nat) (s : Machine) : Plan → Option Cursor
  | .load _ a | .store _ a =>
    if InBounds (s.bank a).toNat then none else some (.ebreak (pc+4) (tested s a))
  | _ => none

def result (pc : Nat) (s : Machine) (v : Plan) : Option State → Option Cursor
  | some t => some (.next (pc + v.width) 0 (finish s v t))
  | none => rejection pc s v

private theorem transfer_result (e : Env) (pc : Nat) {s : Machine} (h : Ready s)
    (store : Bool) (v : Reg) (a : Fin 27) :
    run e (transferPlan store v a).patch pc s =
      result pc s (transferPlan store v a) (step s.vec (access store v (s.bank a).toNat)) := by
  rw [execute_transfer e pc h]
  split
  · rename_i ok
    cases step s.vec (access store v (s.bank a).toNat) with
    | none => cases store <;> simp [result, rejection, transferPlan, ok]
    | some => cases store <;> rfl
  · rename_i bad
    have invalid : ¬ (access store v (s.bank a).toNat).Valid s.vec.mem := by
      rw [access_valid, mapped_iff]; exact fun both => bad both.1
    rw [step_eq_none.mpr invalid]
    cases store <;> simp [transferPlan, result, rejection, bad]

private theorem xor_neg_one (x : Word) : x ^^^ BitVec.ofInt 64 (-1) = ~~~x :=
  BitVec.xor_allOnes

/-- Exact execution on every non-setup patch. No distinctness, successful
step, address, or memory hypothesis. Wrapped arithmetic and masked logical
shifts use the lane operations of `Bin.eval` on the two pre-state groups. -/
theorem execute_body (e : Env) (pc : Nat) {s : Machine} (h : Ready s)
    {v : Plan} {i : Instr} (body : resolve s.bank v = some i) :
    run e v.patch pc s = result pc s v (step s.vec i) := by
  cases v <;> simp only [resolve, Option.some.injEq, reduceCtorEq] at body <;> subst i
  case load d a => exact transfer_result e pc h false d a
  case store d a => exact transfer_result e pc h true d a
  all_goals
    rw [run_patch _ _ _ _ (by simp), expansion, scan_cons, scan_nil, issue, vector,
        ite_eq_left h.cfg]
    first | rfl | simp only [xor_neg_one]; rfl

/-- Binary execution also projects to the existing independent RVV word
interface, rather than just its source-side SIMD lane theorem. -/
theorem execute_bin (e : Env) (pc : Nat) {s : Machine} (h : Ready s)
    (op : Bin) (d a b : Reg) :
    run e (Plan.bin op d a b).patch pc s =
      (Rvv.execute s.cfg s.vec.regs (Rvv.rvword op d a b)).map fun regs =>
        .next (pc+1) 0 { s with vec := { s.vec with regs := regs } } := by
  rw [execute_body e pc h (v := .bin op d a b) (i := .bin op d a b) rfl,
    Rvv.execute_rvword s.vec h.cfg]
  rfl

/-- The target can reach a normal boundary *only* by the corresponding
source step, at the exact next PC and with no residual branch skip. -/
theorem execute_body_iff (e : Env) (pc : Nat) {s : Machine} (h : Ready s)
    {v : Plan} {i : Instr} (body : resolve s.bank v = some i) (q k : Nat) (t : Machine) :
    run e v.patch pc s = some (.next q k t) ↔
      ∃ u, step s.vec i = some u ∧ pc + v.width = q ∧ 0 = k ∧ finish s v u = t := by
  rw [execute_body e pc h body]
  cases step s.vec i with
  | some u => simp [result]
  | none =>
    cases v <;> simp only [result, rejection] <;> try split
    all_goals simp

theorem execute_valid (e : Env) (pc : Nat) {s : Machine} (h : Ready s)
    {v : Plan} {i : Instr} (body : resolve s.bank v = some i) (valid : i.Valid s.vec.mem) :
    run e v.patch pc s = some (.next (pc + v.width) 0 (finish s v (exec s.vec i valid))) :=
  (execute_body_iff e pc h body ..).mpr ⟨_, step_eq_some.mpr ⟨valid, rfl⟩, rfl, rfl, rfl⟩

/-- Forget PC and scratch and collapse both nonsuccess outcomes as the
SIMD partial function does. Use `execute_body` to distinguish them. -/
def completed : Option Cursor → Option State
  | some (.next _ 0 s) => some s.vec
  | _ => none

private theorem rejection_tail (e : Env) (pc : Nat) (s : Machine) (v : Plan) (xs : List Nat) :
    completed ((xs.map decode).foldl (tick e) (rejection pc s v)) = none := by
  induction xs with
  | nil => cases v <;> simp only [rejection] <;> (try split) <;> rfl
  | cons w ws ih =>
    have stop : tick e (rejection pc s v) (decode w) = rejection pc s v := by
      cases v <;> simp only [rejection] <;> (try split) <;> rfl
    rw [List.map_cons, List.foldl_cons, stop]; exact ih

/-- A straight-line block of adjacent vector body rows, starting at any
word PC. `rows` just resolves operands. The equality holds even when a
later address is bad, a store aliases a subsequent load, or RAM is absent. -/
theorem execute_block (e : Env) (pc : Nat) {s : Machine} (h : Ready s)
    {vs : List Plan} {is : List Instr} (rows : vs.map (resolve s.bank) = is.map some) :
    completed (run e (vs.flatMap Plan.patch) pc s) = Simd.run s.vec is := by
  induction vs generalizing s pc is with
  | nil => cases is <;> first | rfl | contradiction
  | cons v vs ih =>
    cases is with
    | nil => contradiction
    | cons i is =>
      obtain ⟨head, tail⟩ := List.cons_eq_cons.mp rows
      rw [List.flatMap_cons, Simd.run_cons]
      have one := execute_body e pc h head
      cases act : step s.vec i with
      | none =>
        rw [act, result] at one
        unfold run at one ⊢
        rw [List.map_append, List.foldl_append, one]
        exact rejection_tail ..
      | some u =>
        rw [act, result] at one
        rw [run_append one, ih _ (h.finish v u) (is := is) (by rw [(finish_frame s v u).2.1]; exact tail),
          finish_vec, Option.bind_some]

end FormLang.Simd.VectorPatch
