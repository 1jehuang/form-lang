import FormLang.Runtime

/-! Register-only Form ISA model, not a hardware timing claim. Any finite sequence
of ADDs writing r2 from r0/r1 (including repeated sources) is legal. Entry gives
all three registers arbitrary values. Exit is fallthrough, with only r2 writable.
No data accesses, instruction fetch model, calls or wrapper code. -/
namespace FormLang.Experiments.ReleaseAdd
open FormLang.Runtime

abbrev Regs := UInt64 × UInt64 × UInt64
abbrev Op := Bool × Bool

def source (s : Regs) (r : Bool) := if r then s.2.1 else s.1

def run : List Op → Regs → Regs
  | [], s => s
  | (x,y) :: rest, s => run rest (s.1, s.2.1, source s x + source s y)

-- All words in this sublanguage fit in the low byte.
def word (n : UInt8) : Artifact := [n,0,0,0,0,0,0,0]

def pack : List Op → Artifact
  | [] => []
  | (x,y) :: rest => word 1 ++ word 2 ++ word (if x then 1 else 0) ++
      word (if y then 1 else 0) ++ pack rest

def bytes := pack [(false,true)]

theorem pack_length (p : List Op) : (pack p).length = 32 * p.length := by
  induction p with
  | nil => rfl
  | cons op rest ih =>
    rcases op with ⟨x,y⟩
    change (pack rest).length + 32 = 32 * (rest.length + 1)
    rw [ih, Nat.mul_succ]

-- The input case cannot change which code is interpreted for these bytes.
theorem pack_injective {p q : List Op} (h : pack p = pack q) : p = q := by
  induction p generalizing q with
  | nil =>
    cases q with
    | nil => rfl
    | cons op q => rcases op with ⟨x,y⟩; contradiction
  | cons op p ih =>
    rcases op with ⟨a,b⟩
    cases q with
    | nil => contradiction
    | cons op q =>
      rcases op with ⟨x,y⟩
      have hx := congrArg (fun bs => bs[16]? == some 1) h
      have hy := congrArg (fun bs => bs[24]? == some 1) h
      have left : a = x := by cases a <;> cases x <;> exact hx
      have right : b = y := by cases b <;> cases y <;> exact hy
      have tail : pack p = pack q := congrArg (List.drop 32) h
      rw [left, right, ih tail]

def meets (s : Regs) (a : Artifact) : Prop :=
  ∃ p, pack p = a ∧ run p s = (s.1, s.2.1, s.1 + s.2.1)

inductive Metric where | records | bytes

def charge (a : Artifact) : Metric → Nat
  | .records => a.length / 32
  | .bytes => a.length

def spec : Spec where
  Case := Regs
  nonempty := ⟨(0,0,0)⟩
  correct a := ∃ p, pack p = a
  cycles _ a := charge a .records

def referenceView : WorldView Metric :=
  ⟨spec, meets, fun _ => charge, fun _ => charge, fun _ _ _ => 0,
    meets, 2^64, fun _ _ _ => False⟩

def policy : ReleaseContract where
  World := Unit
  allowed _ := True
  consistent := ⟨(), trivial⟩
  spec _ := spec
  Metric := Metric
  metricsNonempty := ⟨.records⟩
  behaves _ := meets
  cost _ _ := charge
  body _ _ := charge
  glue _ _ _ _ := 0
  boundaryOK _ := meets
  addressLimit _ := 2^64
  attempted _ _ _ _ := False
  runtimeMinimum := false
  reference v := referenceView = v

theorem correct : policy.Correct () bytes :=
  ⟨⟨[(false,true)], rfl⟩, fun _ => ⟨[(false,true)], rfl, rfl⟩, fun _ _ h => h.elim⟩

theorem swapped : policy.Correct () (pack [(true,false)]) := by
  refine ⟨⟨[(true,false)], rfl⟩, fun s => ⟨[(true,false)], rfl, ?_⟩, fun _ _ h => h.elim⟩
  exact congrArg (fun n => (s.1, s.2.1, n)) (UInt64.add_comm s.2.1 s.1)

theorem floorBytes {a : Artifact} (h : policy.Correct () a) : 32 ≤ a.length := by
  obtain ⟨p, rfl, ok⟩ := h.2.1 (0,0,1)
  cases p with
  | nil => contradiction
  | cons op rest =>
    rcases op with ⟨x,y⟩
    simp [pack, word]

theorem minimum {a : Artifact} (ok : policy.Correct () a) (n : a.length = 32) :
    Released policy a where
  hardwareExact _ := ⟨fun h => ⟨(), trivial, h⟩, fun ⟨_, _, h⟩ => h⟩
  correct _ _ := ok
  pareto _ _ _ b hb _ m := by
    have h := floorBytes hb
    apply Nat.not_lt_of_ge
    cases m with
    | bytes => change a.length ≤ b.length; omega
    | records =>
      change a.length / 32 ≤ b.length / 32
      omega
  boundary _ _ := ok.2.1
  accounted _ _ _ _ := rfl
  runtime := by intro h; contradiction
  safetyFree _ _ b hb := ⟨b, ⟨hb.1, hb.2, fun _ _ h => h.elim⟩,
    fun _ _ => Nat.le_refl _, fun _ => Nat.le_refl _⟩

theorem certificate : Released policy bytes := minimum correct rfl

theorem swappedCertificate : Released policy (pack [(true,false)]) := minimum swapped rfl

theorem tooLong {a : Artifact} (n : 32 < a.length) : ¬ Released policy a := by
  apply rejectsDominated () trivial (0,0,0) correct
  · intro m
    cases m with
    | bytes => exact Nat.le_of_lt n
    | records => change 1 ≤ a.length / 32; omega
  · exact ⟨.bytes, n⟩

/-- No choices of operand order, repeated sources or dead prefixes escape
the shared gate. Each of the two tied solutions needs its own certificate. -/
theorem admission (a : Artifact) :
    Released policy a ↔ a = bytes ∨ a = pack [(true,false)] := by
  constructor
  · intro h
    obtain ⟨p, rfl⟩ := (h.correct () trivial).1
    obtain ⟨q, eq, test⟩ := (h.correct () trivial).2.1 (0,1,0)
    have same := pack_injective eq
    subst q
    match p with
    | [] => contradiction
    | [(x,y)] => cases x <;> cases y <;> first | exact Or.inl rfl | exact Or.inr rfl | contradiction
    | _ :: _ :: _ => exact False.elim (tooLong (by rw [pack_length]; simp) h)
  · rintro (rfl | rfl)
    · exact certificate
    · exact swappedCertificate

def twice := pack [(false,true),(false,true)]

theorem dominated : policy.Correct () twice ∧ ¬ Released policy twice := by
  constructor
  · exact ⟨⟨[(false,true),(false,true)], rfl⟩,
      fun _ => ⟨[(false,true),(false,true)], rfl, rfl⟩, fun _ _ h => h.elim⟩
  · exact tooLong (by decide)

end FormLang.Experiments.ReleaseAdd
