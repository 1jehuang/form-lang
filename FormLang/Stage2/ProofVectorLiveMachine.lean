import FormLang.Stage2.ProofVectorBootEntry
import FormLang.Stage2.NativeLiveExec
import FormLang.Stage2.NativeFetchBytes

/-!
# A live RAM machine for the installed mixed image

The word index PC is relative to the returned boot PC. Code, page tables
and data share physical byte RAM. The environment is NativeFetch's coherent
Sv39/PMP S-mode model with VectorPatch's active-lane RV64V 1.0 projection.
The ordinary backing predicate is fixed before execution. Exclude devices,
interfering writers, asynchronous interruptions and changes to translation
or privilege. A missing step is outside normal completion. It does not
specify a trap code, roll back a faulting vector store or guarantee delivery.
-/
namespace FormLang.Stage2.ProofVector.Live
open Backend.Rv64 NativePhysical NativeTrapRun
open Simd (Word Regs Lane Reg Vec)
open Simd.VectorPatch (Machine Env Op)
open Simd.VectorMixed (execute)
open Boot (Input Start)

structure CPU where
  x : Nat → Word
  cfg : Simd.Rvv.Config
  lanes : Regs
  ram : Bytes

def CPU.machine (c : CPU) (m : Simd.Mem) : Machine := ⟨c.x,c.cfg,c.lanes,m⟩

def CPU.project (c : CPU) (d : Input) := c.machine (d.data c.ram)

def CPU.rd (c : CPU) (r : Nat) := if r = 0 then (0 : Word) else c.x r

def CPU.setX (c : CPU) (r : Nat) (w : Word) :=
  { c with x := fun i => if i = r ∧ r ≠ 0 then w else c.x i }

def CPU.initial (d : Input) (t : NativeBootStub.State) : CPU :=
  ⟨fun r => BitVec.ofNat 64 (t.cpu.rd r),d.cfg,d.lanes,Boot.bytes t⟩

def fetch (t : NativeBootStub.State) (m : Bytes) (i : Nat) : Option Op :=
  (NativeFetch.word t m i).bind Simd.VectorPatch.decode

/-- Translate the effective byte address using the current page tables.
The backing test uses the caller's GP-relative availability map. -/
def Access (d : Input) (t : NativeBootStub.State) (m : Bytes) (va pa : Nat) : Prop :=
  NativeLive.DataAccess t m va pa ∧ d.backed ((va - GP_VA) / 8) = true

def Scalar (d : Input) (t : NativeBootStub.State) (storeOp : Bool) (r a : Nat) (c u : CPU) : Prop :=
  ∃ pa, Access d t c.ram (c.rd a).toNat pa ∧
    u = if storeOp then { c with ram := store c.ram pa (c.rd r).toNat }
      else c.setX r (BitVec.ofNat 64 (readLE c.ram pa 8))

/-- Addresses are resolved separately: a vector can straddle a mapping
boundary. The write order specifies the final state on normal completion
only, not the temporal order of hardware accesses. -/
def write4 (m : Bytes) (pa : Lane → Nat) (v : Vec) : Bytes :=
  let m := store m (pa 0) (v 0).toNat
  let m := store m (pa 1) (v 1).toNat
  let m := store m (pa 2) (v 2).toNat
  store m (pa 3) (v 3).toNat

def Unit (d : Input) (t : NativeBootStub.State) (storeOp : Bool) (v : Reg) (a : Nat) (c u : CPU) : Prop :=
  c.cfg.ready ∧ (c.rd a).toNat + 32 ≤ 2^64 ∧ ∃ pa : Lane → Nat,
    (∀ i, Access d t c.ram ((c.rd a).toNat + 8*i.val) (pa i)) ∧
    u = if storeOp then { c with ram := write4 c.ram pa (c.lanes v) }
      else { c with lanes := fun r => if r = v then
        (fun i => BitVec.ofNat 64 (readLE c.ram (pa i) 8)) else c.lanes r }

def memory : Op → Bool
  | .rv (.ld ..) | .rv (.sd ..) | .unit64 .. => true
  | _ => false

/-- Run a non-memory operation on just the register projection. The
memory arguments in this branch are never used for a load or store. -/
def Registers (e : Env) (op : Op) (i : Nat) (c : CPU) (j : Nat) (u : CPU) : Prop :=
  ∃ v, execute e i (c.machine (fun _ => none)) op = some (j,v) ∧
    u = ⟨v.x,v.cfg,v.vec.regs,c.ram⟩

def Exec (d : Input) (t : NativeBootStub.State) (e : Env) (op : Op)
    (i : Nat) (c : CPU) (j : Nat) (u : CPU) : Prop :=
  match op with
  | .rv (.ld r a) => j = i+1 ∧ Scalar d t false r a c u
  | .rv (.sd r a) => j = i+1 ∧ Scalar d t true r a c u
  | .unit64 st v a => j = i+1 ∧ Unit d t st v a c u
  | _ => Registers e op i c j u

inductive Run (d : Input) (t : NativeBootStub.State) (e : Env) :
    Nat → CPU → Nat → CPU → Nat → Prop where
  | refl {i c} : Run d t e i c i c 0
  | step {i c op j u k v n} : fetch t c.ram i = some op → Exec d t e op i c j u →
      Run d t e j u k v n → Run d t e i c k v (n+1)

end FormLang.Stage2.ProofVector.Live
