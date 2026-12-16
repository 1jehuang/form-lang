import FormLang.Simd.VectorPatch
import FormLang.Simd.VectorPlan

/-!
# Two fetched machines for the mixed SIMD output

`source` decodes four consecutive **u64 cells** at each compact PC. The
setup count is taken from the image, not passed in by the caller. This is
word semantics for the mixed format, not the unbounded `Isa.MSt` model:
scalar addition wraps, scalar subtraction saturates and vector arithmetic
uses `Simd.step`. Both kinds of transfer see the same optional RAM words.

`native` fetches just one **u32 word** at its current PC. It extends the
patch instruction projection with the rest of the scalar backend. Neither
machine consults the reserved program, a site map or a width oracle. PCs
count rows and instructions respectively, relative to the start of each
immutable image. As in `VectorPatch.Machine`, this models normal completion,
not trap delivery or devices. In particular the restriction to backed RAM
on scalar accesses is a source precondition, not a claim that the target
inserts bounds checks before shifting a scalar address.
-/
namespace FormLang.Simd.VectorMixed
open Relocation VectorPatch Backend.Rv64 Stage2

structure Source where
  bank : Fin 27 → Word
  vec : State

/-- All scalar homes, every projected vector lane and the entire RAM map,
including its domain of definition. No scalar scratch or configuration. -/
def observe (t : Machine) : Source := ⟨t.bank, t.vec⟩

def Source.reg (s : Source) (r : Nat) : Word := if h : r < 27 then s.bank ⟨r, h⟩ else 0

def Source.set (s : Source) (r : Nat) (w : Word) : Source :=
  { s with bank := fun i => if i.val = r then w else s.bank i }

def Source.clear (s : Source) (n : Nat) : Source :=
  { s with vec := { s.vec with regs := fun r => if r.val < n then fun _ => 0 else s.vec.regs r } }

def write (m : Mem) (a : Nat) (w : Word) : Mem := fun q => if q = a then some w else m q

/-- The scalar subset left by compaction. No fence, subword or MMIO. -/
def basic (s : Source) : Isa.Basic → Option Source
  | .li d n => some (s.set d (BitVec.ofNat 64 n))
  | .add d a b => some (s.set d (s.reg a + s.reg b))
  | .sub d a b => some (s.set d (BitVec.ofNat 64 ((s.reg a).toNat - (s.reg b).toNat)))
  | .ld d a =>
    let p := (s.reg a).toNat
    if Ram p then (s.vec.mem p).map (s.set d) else none
  | .st a b =>
    let p := (s.reg a).toNat
    if Ram p then (s.vec.mem p).map fun _ =>
      { s with vec := { s.vec with mem := write s.vec.mem p (s.reg b) } }
    else none
  | _ => none

def jump {α : Type} (pc : Nat) (d : Int) (s : α) : Option (Nat × α) :=
  if 0 ≤ (pc : Int) + d then some (((pc : Int) + d).toNat, s) else none

theorem jump_to {α : Type} {pc q : Nat} {d : Int} (s : α) (eq : (pc : Int) + d = q) :
    jump pc d s = some (q, s) := by simp [jump, eq]

def executeRow (pc : Nat) (s : Source) : Row → Option (Nat × Source)
  | .scalar (.basic b) => (basic s b).map (pc+1, ·)
  | .scalar (.bz r d) => if s.reg r = 0 then jump pc d s else some (pc+1, s)
  | .scalar (.jmp d) => jump pc d s
  | .vector (.init n) => some (pc+1, s.clear n)
  | .vector v => do
    let ins ← VectorPatch.resolve s.bank v
    let u ← Simd.step s.vec ins
    return (pc+1, { s with vec := u })

def decodeRow (n : Nat) : List Nat → Option Row
  | [op,d,a,b] =>
    if op < 16 then (Isa.decode1 op d a b).map Row.scalar
    else if op = 16 then
      if 0 < d ∧ d ≤ 16 ∧ a = 0 ∧ b = 0 then some (.vector (.init d)) else none
    else (VectorPlan.decode n op d a b).map Row.vector
  | _ => none

def fetchRow (cells : List Nat) (pc : Nat) : Option Row :=
  decodeRow (cells[1]?.getD 0) ((cells.drop (4*pc)).take 4)

def source (cells : List Nat) (pc : Nat) (s : Source) :=
  (fetchRow cells pc).bind (executeRow pc s)

/-- Scalar effective addresses are byte addresses. Missing backing, an
unaligned address and non-RAM are outside this projection. -/
def index (addr : Word) : Option Nat :=
  let a := (addr.toNat - GP_VA) / 8
  if GP_VA ≤ addr.toNat ∧ addr.toNat % 8 = 0 ∧ Ram a then some a else none

/-- Additional scalar operations not executed in a forward patch. This
includes a taken zero-displacement BEQ, where `VectorPatch.branch` cannot
use a forward skip. ADDIW sign-extends the low 32 bits. -/
private def extra (pc : Nat) (t : Machine) : Op → Option (Nat × Machine)
  | .rv (.addiw d r x) =>
    some (pc+1, t.setX d (BitVec.ofInt 64 (sext32 ((t.rd r).toNat + x))))
  | .rv (.sub d a b) => some (pc+1, t.setX d (t.rd a - t.rd b))
  | .rv (.sltu d a b) => some (pc+1, t.setX d (if t.rd a < t.rd b then 1 else 0))
  | .rv (.and d a b) => some (pc+1, t.setX d (t.rd a &&& t.rd b))
  | .rv (.ld d a) => do
    let p ← index (t.rd a)
    let w ← t.vec.mem p
    return (pc+1, t.setX d w)
  | .rv (.sd b a) => do
    let p ← index (t.rd a)
    let _ ← t.vec.mem p
    return (pc+1, { t with vec := { t.vec with mem := write t.vec.mem p (t.rd b) } })
  | .rv (.beq a b d) => if t.rd a = t.rd b then jump pc d t else some (pc+1, t)
  | .rv (.j d) => jump pc d t
  | _ => none

/-- The skip counter belongs only to the forward scanning proof. Fetch here
continues at the actual successor PC. EBREAK and ECALL have no normal step. -/
def execute (e : Env) (pc : Nat) (t : Machine) (op : Op) : Option (Nat × Machine) :=
  match issue e pc t op with
  | some (.next q _ u) => some (q, u)
  | some (.ebreak ..) => none
  | none => extra pc t op

theorem execute_beq (e : Env) (pc : Nat) (t : Machine) (a b : Nat) (d : Int) :
    execute e pc t (.rv (.beq a b d)) =
      if t.rd a = t.rd b then jump pc d t else some (pc+1, t) := by
  by_cases eq : t.rd a = t.rd b
  · by_cases pos : 0 < d.toNat
    · simp only [execute, issue, eq, ite_true, branch, pos, jump, show 0 ≤ (pc : Int) + d by omega]
      congr 2
      omega
    · simp [execute, issue, eq, branch, pos, extra]
  · simp [execute, issue, eq, advance]

theorem execute_ld (e : Env) (pc : Nat) (t : Machine) (d a : Nat) :
    execute e pc t (.rv (.ld d a)) = ((index (t.rd a)).bind t.vec.mem).map
      (fun w => (pc+1, t.setX d w)) := by
  simp only [execute, issue, extra, Option.bind_eq_bind, Option.map_eq_bind, Option.bind_assoc]
  rfl

theorem execute_sd (e : Env) (pc : Nat) (t : Machine) (b a : Nat) :
    execute e pc t (.rv (.sd b a)) = (index (t.rd a)).bind fun p =>
      (t.vec.mem p).map fun _ =>
        (pc+1, { t with vec := { t.vec with mem := write t.vec.mem p (t.rd b) } }) := by
  simp only [Option.map_eq_bind]
  rfl

def fetch (code : List Nat) (pc : Nat) : Option Op := code[pc]?.bind VectorPatch.decode

def native (e : Env) (code : List Nat) (pc : Nat) (t : Machine) :=
  (fetch code pc).bind (execute e pc t)

def unpack (width : Nat) (bytes : Artifact.Bytes) :=
  HostPacking.unpack width bytes (bytes.length / width)

/-- Arbitrary finite prefixes, counting successful fetch/execute steps.
The count is not a cycle cost or the number of words in the image. -/
inductive Path {α : Type} (f : Nat → α → Option (Nat × α)) : Nat → α → Nat → α → Nat → Prop
  | refl {pc s} : Path f pc s pc s 0
  | step {pc s q t last u n} : f pc s = some (q,t) → Path f q t last u n →
      Path f pc s last u (n+1)

theorem Path.trans {α : Type} {f : Nat → α → Option (Nat × α)} {p q r m n : Nat} {s t u : α}
    (a : Path f p s q t m) (b : Path f q t r u n) : Path f p s r u (m+n) := by
  induction a with
  | refl => simpa using b
  | step first _ ih => rw [Nat.add_right_comm]; exact .step first (ih b)

end FormLang.Simd.VectorMixed
