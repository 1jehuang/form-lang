import FormLang.Stage2.SimdGuestRun
import FormLang.Simd.VectorPlanFrame
import FormLang.Stage1.Run

/-!
# Slot 37: boundaries between the source loops

The staged data are the scalar backend's reservation, not a list of final
instructions. In particular the patch writes into that very input buffer.
The marker map and the output are not assumed to be zero on entry.
-/
namespace FormLang.Stage2.SimdGuest
open Simd.Relocation Simd.Relocation.VectorPlan SelfHost

def imageBase (p : List Row) := 8500003 + (cells p).length
def bodyBase (p : List Row) := imageBase p + (Isa.assemble (reserve p)).length
def tableBase (p : List Row) (raw : List Nat) := bodyBase p + raw.length
def groups (p : List Row) := (cells p)[1]?.getD 0

structure Input (p : List Row) (raw : List Nat) : Prop where
  valid : Valid p
  fields : ∀ ins ∈ reserve p, operands ins = true
  capacity : (Isa.assemble (reserve p)).length ≤ 65536
  edges : Edges p
  scalar : ScalarPayload p raw

structure Tables (m : Nat → Nat) : Prop where
  vd : ∀ i < 16, m (8950000 + i) = 256 * i
  vs2 : ∀ i < 16, m (8950100 + i) = 2097152 * i
  vs1 : ∀ i < 16, m (8950200 + i) = 65536 * i
  rs1 : ∀ i < 27, m (8950300 + i) = 163840 + 32768 * i
  add : m 8950422 = 33554519
  sub : m 8950423 = 167772247
  mul : m 8950424 = 2516590679
  band : m 8950425 = 637534295
  bor : m 8950426 = 704643159
  bxor : m 8950427 = 771752023
  shl : m 8950428 = 2516582487
  shr : m 8950429 = 2717909079

structure Started (p : List Row) (raw : List Nat) (s : St) : Prop where
  plans : At s.mem 8500003 (cells p)
  isa : At s.mem (imageBase p) (Isa.assemble (reserve p))
  payload : At s.mem (bodyBase p) raw
  entries : At s.mem (tableBase p raw) (nativeTable p)
  tables : Tables s.mem
  status : s.mem 524286 = 0
  plan : s.regs R.plan = 8500003
  image : s.regs R.image = imageBase p
  body : s.regs R.body = bodyBase p
  stop : s.regs R.end = tableBase p raw - 1
  table : s.regs R.table = tableBase p raw
  src : s.regs R.src = imageBase p
  rv : s.regs R.rv = bodyBase p
  out : s.regs R.out = 9000000
  row : s.regs R.row = 0
  pc : s.regs R.pc = 0
  n : s.regs R.n = groups p

/-- Absolute old targets are temporary. Only the second pass writes the
new displacements relative to compact row numbers. -/
def pendingRow (pc : Nat) : Row → List Nat
  | .vector v => v.cells
  | .scalar (.bz d off) => [6, d, 0, pc + (Isa.encInt off).2]
  | .scalar (.jmp off) =>
    let (d, a) := Isa.encInt off
    [7, d, if d = 1 then pc - a else pc + a, 0]
  | .scalar ins => Isa.encode ins

def pendingRows (p : List Row) := p.mapIdx fun i r => pendingRow (oldPC p i) r

def fields (s : St) := [s.regs R.op, s.regs R.d, s.regs R.a, s.regs R.b]

/-- `record` has already written the map entry, checked the boundary and
loaded the reservation row. Only unread payload words are still raw. -/
structure Dispatch (p : List Row) (raw : List Nat) (i : Nat) (s : St) : Prop where
  plans : At s.mem 8500003 (cells p)
  isa : At s.mem (imageBase p) (Isa.assemble (reserve p))
  payload : At s.mem (bodyBase p + offset p i) (raw.drop (offset p i))
  entries : At s.mem (tableBase p raw) (nativeTable p)
  tables : Tables s.mem
  plan : s.regs R.plan = 8500003 + (cells (p.take i)).length
  image : s.regs R.image = imageBase p
  body : s.regs R.body = bodyBase p
  stop : s.regs R.end = tableBase p raw - 1
  table : s.regs R.table = tableBase p raw
  src : s.regs R.src = imageBase p + 4 * oldPC p i
  rv : s.regs R.rv = bodyBase p + offset p i
  pc : s.regs R.pc = oldPC p i
  n : s.regs R.n = groups p

/-- The scalar and vector paths share this exact register convention just
before the four stores at `emit`. Temporary registers are unrestricted. -/
structure Emit (r : Row) (s t : St) : Prop where
  image : t.regs R.image = s.regs R.image
  body : t.regs R.body = s.regs R.body
  stop : t.regs R.end = s.regs R.end
  table : t.regs R.table = s.regs R.table
  n : t.regs R.n = s.regs R.n
  out : t.regs R.out = s.regs R.out
  row : t.regs R.row = s.regs R.row
  plan : t.regs R.plan = s.regs R.plan + (cells [r]).length
  src : t.regs R.src = s.regs R.src + 4 * (r.old.length - 1)
  pc : t.regs R.pc = s.regs R.pc + (r.old.length - 1)
  rv : t.regs R.rv = s.regs R.rv + r.words
  values : fields t = pendingRow (s.regs R.pc) r

structure Replaced (v : Plan) (s t : St) : Prop where
  patch : At t.mem (s.regs R.rv) v.patch
  zeros : ∀ k, 0 < k → k < v.width → t.mem (8900000 + (s.regs R.pc + k)) = 0
  same : ∀ a, (a < s.regs R.rv ∨ s.regs R.rv + v.width ≤ a) →
    (a ≤ 8900000 + s.regs R.pc ∨ 8900000 + s.regs R.pc + v.width ≤ a) → t.mem a = s.mem a

def VectorCut : Prop := ∀ {p raw i v s}, Input p raw → p[i]? = some (Row.vector v) →
  Dispatch p raw i s → ∃ t, Run B.vector s B.emit t ∧ Emit (.vector v) s t ∧ Replaced v s t

def ScalarCut : Prop := ∀ {p raw i ins s}, Input p raw → p[i]? = some (Row.scalar ins) →
  Dispatch p raw i s → fields s = Isa.encode ins →
  ∃ t, Run B.scalar s B.emit t ∧ Emit (.scalar ins) s t ∧ t.mem = s.mem

structure Finished (p : List Row) (raw : List Nat) (s : St) : Prop where
  plan : s.regs R.plan = s.regs R.image
  row : s.regs R.row = p.length
  rv : s.regs R.rv = s.regs R.end
  body : s.regs R.body = bodyBase p
  stop : s.regs R.end = tableBase p raw - 1
  out : s.regs R.out = 9000000 + 4 * p.length
  pc : s.regs R.pc = (reserve p).length
  map : At s.mem 8900000 (markers p)
  pending : At s.mem 9000000 (pendingRows p).flatten
  payload : At s.mem (bodyBase p) (patched p raw)
  status : s.mem 524286 = 0

def RecordCut : Prop := ∀ {p raw s}, Input p raw → Started p raw s →
  ∃ t, Run B.record s B.finish t ∧ Finished p raw t

structure Published (rows : List (List Nat)) (code : List Nat) (m : Nat → Nat) : Prop where
  output : At m 9000000 (rows.flatten ++ code)
  split : m 524285 = rows.flatten.length
  status : m 524286 = 0
  total : m 524287 = rows.flatten.length + code.length

def FinishCut : Prop := ∀ {p raw rows s}, Input p raw → compact p = some rows →
  Finished p raw s → ∃ t, Run B.finish s B.halt t ∧ Published rows (patched p raw) t.mem

end FormLang.Stage2.SimdGuest
