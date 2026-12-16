import FormLang.Simd.VectorMixedRow

/-!
# Distinguishing faults from a normal exit

`Addressed` excludes MMIO and overlarge unguarded scalar indices. It puts
**no** bound on vector addresses and requires no RAM to be present. A bad
vector range reaches EBREAK. A legal range without backing reaches exactly
the corresponding scalar/vector access. Neither stopping case can be
mistaken for a normal ECALL. No architecture-specific trap delivery,
rollback, inter-lane order or page-fault priority is inferred.
-/
namespace FormLang.Simd.VectorMixed
open Relocation VectorPatch Backend.Rv64

/-- The address precondition for a row, not a premise of successful access. -/
def Addressed (s : Source) : Row → Prop
  | .scalar (.basic (.ld _ a)) | .scalar (.basic (.st a _)) => Ram (s.reg a).toNat
  | _ => True

/-- Classified by the compact row, offset in its expansion and pending
native instruction. Unavailable words are distinct from the explicit trap. -/
inductive Failure (s : Source) : Row → Nat → Op → Prop where
  | ld {d a} : Ram (s.reg a).toNat → s.vec.mem (s.reg a).toNat = none →
      Failure s (.scalar (.basic (.ld d a))) 2 (.rv (.ld (5+d) 4))
  | st {a b} : Ram (s.reg a).toNat → s.vec.mem (s.reg a).toNat = none →
      Failure s (.scalar (.basic (.st a b))) 2 (.rv (.sd (5+b) 4))
  | guard {store r a} : ¬ InBounds (s.bank a).toNat →
      Failure s (.vector (transferPlan store r a)) 4 .ebreak
  | unit {store r a} : InBounds (s.bank a).toNat → ¬ supplied s.vec.mem (s.bank a).toNat →
      Failure s (.vector (transferPlan store r a)) 7 (.unit64 store r 4)

theorem Failure.not_ecall {s : Source} {r : Row} {k : Nat} {op : Op} (h : Failure s r k op) :
    op ≠ .rv .ecall := by cases h <;> nofun

def Frontier (e : Env) (code : List Nat) (pc : Nat) (s : Machine) (r : Row) : Prop :=
  ∃ k t op, Failure (observe s) r k op ∧ Stalled e code pc s (pc+k) t op

variable {p : List Row} {rows : List (List Nat)} {raw : List Nat} {i : Nat} {e : Env} {s : Machine}

private theorem transfer_fault (e : Env) (payload : ScalarPayload p raw) (ready : Ready s)
    {store : Bool} {r : Reg} {a : Fin 27} (src : p[i]? = some (.vector (transferPlan store r a)))
    (fail : ¬ Mapped s.vec.mem (s.bank a).toNat) :
    Frontier e (patched p raw) (offset p i) s (.vector (transferPlan store r a)) := by
  by_cases ok : InBounds (s.bank a).toNat
  · have missing : ¬ supplied s.vec.mem (s.bank a).toNat :=
      fun backing => fail ((mapped_iff ..).mpr ⟨ok, backing⟩)
    exact ⟨_, _, _, .unit ok missing, missing_word e payload ready src ok missing⟩
  · exact ⟨_, _, _, .guard ok, bad_guard e payload ready src ok⟩

private theorem body_fault (e : Env) (payload : ScalarPayload p raw) (ready : Ready s)
    {v : Plan} {n : Nat} (src : p[i]? = some (.vector v)) (valid : v.Valid n)
    (stop : executeRow i (observe s) (.vector v) = none) :
    Frontier e (patched p raw) (offset p i) s (.vector v) := by
  obtain ⟨op, resolved, _⟩ := resolve_valid valid s.bank
  rw [body_eq valid _ _ resolved, Option.map_eq_none_iff] at stop
  have invalid : ¬ op.Valid s.vec.mem := step_eq_none.mp stop
  cases v with
  | load d a =>
    cases resolved
    exact transfer_fault e payload ready (store := false) (r := d) (a := a) src invalid
  | store r a =>
    cases resolved
    exact transfer_fault e payload ready (store := true) (r := r) (a := a) src invalid
  | _ => cases resolved <;> exact False.elim (invalid trivial)

private theorem basic_fault (e : Env) (h : Program p rows raw) (ready : Ready s)
    {b : Isa.Basic} (src : p[i]? = some (.scalar (.basic b)))
    (addr : Addressed (observe s) (.scalar (.basic b)))
    (stop : executeRow i (observe s) (.scalar (.basic b)) = none) :
    Frontier e (patched p raw) (offset p i) s (.scalar (.basic b)) := by
  rw [executeRow, Option.map_eq_none_iff] at stop
  obtain ⟨chunk, lower, span⟩ := scalar_chunk h.scalar src
  change lowerB b = .ok chunk at lower
  cases b with
  | ld d a =>
    obtain ⟨_, ha, rfl⟩ := lowerB_ld lower
    change Ram ((observe s).reg a).toNat at addr
    simp only [basic] at stop
    rw [ite_eq_left addr, Option.map_eq_none_iff] at stop
    refine ⟨_, s.setX 4 (effective (s.rd (5+a))), _, .ld addr stop, ?_⟩
    rw [observe_reg _ ha] at addr stop
    exact missing_scalar e ready span (.inl ⟨_, rfl⟩) addr stop
  | st a b =>
    obtain ⟨ha, _, rfl⟩ := lowerB_st lower
    change Ram ((observe s).reg a).toNat at addr
    simp only [basic] at stop
    rw [ite_eq_left addr, Option.map_eq_none_iff] at stop
    refine ⟨_, s.setX 4 (effective (s.rd (5+a))), _, .st addr stop, ?_⟩
    rw [observe_reg _ ha] at addr stop
    exact missing_scalar e ready span (.inr ⟨_, rfl⟩) addr stop
  | fence => exact False.elim (h.typed.no_fence (List.mem_iff_getElem?.mpr ⟨_, src⟩))
  | li | add | sub => contradiction
  | ldw | stw => cases lower

/-- In-range compact fetches cannot silently stop. Scalar address validity
is the only address restriction here and is needed only for LD/ST, whose
emitter inserts no software guard. -/
theorem Program.fault (h : Program p rows raw) (entry : Entry e i s) (lt : i < p.length)
    (address : ∀ r, fetchRow rows.flatten i = some r → Addressed (observe s) r)
    (stop : source rows.flatten i (observe s) = none) :
    ∃ r, fetchRow rows.flatten i = some r ∧ Frontier e (patched p raw) (offset p i) s r := by
  obtain ⟨r, read, site⟩ := h.site lt
  rw [source, read, Option.bind_some] at stop
  refine ⟨_, read, ?_⟩
  cases site with
  | setup => contradiction
  | vector pos src valid => exact body_fault e h.scalar ((entry_body pos).mp entry) src valid stop
  | @basic b pos src =>
    exact basic_fault e h ((entry_body pos).mp entry) src (address _ read) stop
  | control _ src _ _ _ delta word =>
    obtain ⟨_, _, act, _⟩ := control e s src delta word
    rw [act] at stop; contradiction

end FormLang.Simd.VectorMixed
