import FormLang.Simd.VectorPatchDecode

/-!
# RV64V 1.0 forward fragment, normal-completion projection

Assume aligned, immutable instruction fetch, no asynchronous interference,
RV64I + Zicsr, V 1.0 with the specified VLEN and normal execution of the
represented instructions. `Env` states the two additional setup capabilities.
`writableVS` means S-mode may set sstatus.VS, enabling use of vector state.
`e64m2` is support for that vtype. For a nontrapping rejection of vtype the
ISA sets vill and vl=0. There is *no* assumption that a patch ran or that it
returned a particular vl. The full-V success path has VLEN ≥ 128, so AVL=4
is at most VLMAX and the specification leaves no choice of vl.

As in `Rvv`, project just the first four active e64 elements of each m2
group. VS dirtiness, tail-agnostic values, other CSRs and timing are not
observed. RAM is projected to available little-endian doublewords at
`GP_VA + 8*i`, not device or concurrent memory. See `transfer_bytes` for
translation of all 32 addresses under the production page tables. `none`
means outside this normal-completion model (including missing backing),
*not* rollback, a specific page fault or a breakpoint. An executed EBREAK
is a distinct stop, at its own PC, before trap delivery or debug handling.
-/
namespace FormLang.Simd.VectorPatch
open Relocation Backend.Rv64

structure Env where
  writableVS : Bool
  e64m2 : Bool

structure Machine where
  x : Nat → Word
  cfg : Rvv.Config
  vec : State

def Machine.rd (s : Machine) (r : Nat) : Word := if r = 0 then 0 else s.x r

def Machine.setX (s : Machine) (r : Nat) (w : Word) : Machine :=
  { s with x := fun i => if i = r ∧ r ≠ 0 then w else s.x i }

def Machine.bank (s : Machine) (a : Fin 27) := s.rd (home a)

/-- Invariant at the start of each body patch. x4 is unconstrained. -/
structure Ready (s : Machine) : Prop where
  cfg : s.cfg.ready
  upper : s.rd 1 = 16777213
  lower : s.rd 2 = 4093
  gp : s.rd 3 = BitVec.ofNat 64 GP_VA

@[simp] theorem rd_setX (s : Machine) {r : Nat} (w : Word) (hr : r ≠ 0) :
    (s.setX r w).rd r = w := by simp [Machine.rd, Machine.setX, hr]

@[simp] theorem rd_setX_ne (s : Machine) (r i : Nat) (w : Word) (ne : i ≠ r) :
    (s.setX r w).rd i = s.rd i := by simp [Machine.rd, Machine.setX, ne]

@[simp] theorem setX_setX (s : Machine) (r : Nat) (w v : Word) :
    (s.setX r w).setX r v = s.setX r v := by
  unfold Machine.setX
  congr 1
  funext i; dsimp only; split <;> rfl

@[simp] theorem bank_setX (s : Machine) (r : Nat) (w : Word) (hr : r < 5) :
    (s.setX r w).bank = s.bank := by
  funext a
  exact rd_setX_ne s _ _ _ (by unfold home; omega)

theorem Ready.setX4 {s : Machine} (h : Ready s) (w : Word) : Ready (s.setX 4 w) :=
  ⟨h.cfg, by simpa using h.upper, by simpa using h.lower, by simpa using h.gp⟩

/-- In the invalid case `sew = lmul = 0` represents vill, not an admitted
configuration. For AVL=4 and power-of-two VLEN the middle, discretionary
stripmining case `VLMAX < AVL < 2*VLMAX` does not occur. -/
def configure (e : Env) (c : Rvv.Config) : Rvv.Config :=
  if e.e64m2 then
    { c with sew := 64, lmul := 2, vl := min 4 (2 * c.vlen / 64), vstart := 0 }
  else { c with sew := 0, lmul := 0, vl := 0, vstart := 0 }

def supplied (m : Mem) (p : Nat) : Prop := ∀ i : Lane, (m (p + i.val)).isSome = true

instance (m : Mem) (p : Nat) : Decidable (supplied m p) := by
  unfold supplied; infer_instance

/-- Convert a byte address, *not* an assumed Form word index. No UART or
window guard is baked into this conversion or into `unit64`. -/
def wordIndex (addr : Word) : Option Nat :=
  if GP_VA ≤ addr.toNat ∧ addr.toNat % 8 = 0 ∧ addr.toNat + 32 ≤ 2^64 then
    some ((addr.toNat - GP_VA) / 8)
  else none

/-- Unmasked unit-stride EEW=SEW=64, vl=4, vstart=0. Read low lane first
in the *address* projection, with no claim of inter-lane temporal ordering. -/
def unit64 (store : Bool) (v : Reg) (addr : Word) (t : State) : Option State := do
  let p ← wordIndex addr
  if supplied t.mem p then
    if store then
      let m : Mem := fun q =>
        if h : p ≤ q ∧ q < p+4 then some (t.regs v ⟨q-p, by omega⟩) else t.mem q
      return { t with mem := m }
    else return t.set v (fun i => (t.mem (p + i.val)).getD 0)
  else none

/-- The next PC is absolute in words. `skip` counts the intervening words
of a forward branch which are *not executed*. A stopped cursor is absorbing. -/
inductive Cursor where
  | next (pc skip : Nat) (s : Machine)
  | ebreak (pc : Nat) (s : Machine)

def advance (pc : Nat) (s : Machine) := some (Cursor.next (pc+1) 0 s)

def branch (pc delta : Nat) (s : Machine) :=
  if 0 < delta then some (Cursor.next (pc+delta) (delta-1) s) else none

def vector (pc : Nat) (s : Machine) (d : Reg) (lanes : Vec) : Option Cursor :=
  if s.cfg.ready then advance pc { s with vec := s.vec.set d lanes } else none

/-- Execute one decoded operation. The `rv` cases are the needed subset
of the backend decoder, here on fixed-width, wrapping scalar words. -/
def issue (e : Env) (pc : Nat) (s : Machine) : Op → Option Cursor
  | .rv (.addi d a x) => advance pc (s.setX d (s.rd a + BitVec.ofInt 64 x))
  | .rv (.lui d x) => advance pc (s.setX d (BitVec.ofInt 64 (x * 4096)))
  | .rv (.slli d a sh) => advance pc (s.setX d (s.rd a <<< sh))
  | .rv (.add d a b) => advance pc (s.setX d (s.rd a + s.rd b))
  | .rv (.beq a b delta) =>
    if s.rd a = s.rd b then branch pc delta.toNat s else advance pc s
  | .rv _ => none
  | .bltu a b delta => if s.rd a < s.rd b then branch pc delta s else advance pc s
  | .bgeu a b delta => if s.rd b ≤ s.rd a then branch pc delta s else advance pc s
  | .csrsStatus a =>
    if e.writableVS then
      let on := s.cfg.enabled || (s.rd a).getLsbD 9 || (s.rd a).getLsbD 10
      advance pc { s with cfg := { s.cfg with enabled := on } }
    else none
  | .vset4 d =>
    if s.cfg.enabled then
      let c := configure e s.cfg
      advance pc { s.setX d (BitVec.ofNat 64 c.vl) with cfg := c }
    else none
  | .ebreak => some (.ebreak pc s)
  | .mvvi d x => vector pc s d (fun _ => BitVec.ofInt 64 x)
  | .mvvv d a => vector pc s d (s.vec.regs a)
  | .mvvx d a => vector pc s d (fun _ => s.rd a)
  | .xorvi d a x => vector pc s d (fun i => s.vec.regs a i ^^^ BitVec.ofInt 64 x)
  | .vv op d a b => vector pc s d (fun i => op.eval (s.vec.regs a i) (s.vec.regs b i))
  | .unit64 store v a =>
    if s.cfg.ready then (unit64 store v (s.rd a) s.vec).bind fun t => advance pc { s with vec := t }
    else none

def tick (e : Env) : Option Cursor → Option Op → Option Cursor
  | some (.next pc 0 s), op => op.bind (issue e pc s)
  | some (.next pc (k+1) s), _ => some (.next pc k s)
  | stop, _ => stop

def run (e : Env) (code : List Nat) (pc : Nat) (s : Machine) : Option Cursor :=
  (code.map decode).foldl (tick e) (some (.next pc 0 s))

def scan (e : Env) (ops : List Op) (start : Option Cursor) : Option Cursor :=
  (ops.map some).foldl (tick e) start

theorem run_patch (e : Env) (v : Plan) (pc : Nat) (s : Machine)
    (groups : ∀ n, v = .init n → n ≤ 16) :
    run e v.patch pc s = scan e (expansion v) (some (.next pc 0 s)) := by
  rw [run, decode_patch v groups, scan]

theorem run_append {e : Env} {xs : List Nat} {pc pc' : Nat} {s t : Machine}
    (h : run e xs pc s = some (.next pc' 0 t)) (ys : List Nat) :
    run e (xs ++ ys) pc s = run e ys pc' t := by
  unfold run at *
  rw [List.map_append, List.foldl_append, h]

theorem scan_append (e : Env) (xs ys : List Op) (c : Option Cursor) :
    scan e (xs ++ ys) c = scan e ys (scan e xs c) := by
  simp only [scan, List.map_append, List.foldl_append]

@[simp] theorem scan_nil (e : Env) (c : Option Cursor) : scan e [] c = c := rfl

theorem scan_cons (e : Env) (op : Op) (ops : List Op) (pc : Nat) (s : Machine) :
    scan e (op :: ops) (some (.next pc 0 s)) = scan e ops (issue e pc s op) := rfl

theorem scan_skip (e : Env) (op : Op) (ops : List Op) (pc k : Nat) (s : Machine) :
    scan e (op :: ops) (some (.next pc (k+1) s)) = scan e ops (some (.next pc k s)) := rfl

@[simp] theorem scan_stop (e : Env) (ops : List Op) (pc : Nat) (s : Machine) :
    scan e ops (some (.ebreak pc s)) = some (.ebreak pc s) := by
  induction ops with
  | nil => rfl
  | cons _ _ ih => exact ih

@[simp] theorem scan_none (e : Env) (ops : List Op) : scan e ops none = none := by
  induction ops with
  | nil => rfl
  | cons _ _ ih => exact ih

end FormLang.Simd.VectorPatch
