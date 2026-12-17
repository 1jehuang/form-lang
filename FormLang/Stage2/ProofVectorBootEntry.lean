import FormLang.Stage2.ProofVectorBootImage

/-!
# From the resident reset stub to the initial RV64V machine

The stub is `NativeBootStub`'s uninterrupted M-mode model, with reset
MPP=M and the specified writable CSRs, PMP and Sv39. Its mstatus projection
observes MPP, **not VS**. The S-mode vector configuration and active lanes
are therefore independent inputs, including the case VS is initially off.
The payload, not the stub, requests VS. Data are the available GP-relative
little-endian RAM words, using `NativeMapping`'s static translation. This is
not a proof of firmware, live translation, device access or coherence.
-/
namespace FormLang.Stage2.ProofVector.Boot
open Backend.Rv64 NativeBootstrap NativePhysical
open NativeTrapRun (view place placed place_outside Resident)
open Simd.VectorPatch (Env Machine Op)
open Simd.VectorMixed (observe Entry fetch)

/-- The pre-placement bytes can be arbitrary. `backed` names the words
with ordinary, noninterfering read/write backing. This never admits the
UART page. The host need not clear x1, x2, or any vector register. -/
structure Input where
  ram : NativePhysical.Bytes
  regs : Nat → Nat
  counter : Nat
  cfg : Simd.Rvv.Config
  lanes : Simd.Regs
  backed : Nat → Bool := fun _ => true

def Input.cpu (d : Input) (file : Artifact.Bytes) : RSt :=
  ⟨d.regs, view (place file d.ram)⟩

def bytes (t : NativeBootStub.State) : NativePhysical.Bytes := fun a => UInt8.ofNat (t.cpu.mem a)

def Input.data (d : Input) (ram : NativePhysical.Bytes) : Simd.Mem := fun a =>
  if Simd.Ram a ∧ d.backed a = true then some (BitVec.ofNat 64 (ramCells ram a)) else none

/-- The source is specified without the ELF or the result of executing it. -/
def Input.source (d : Input) : Simd.VectorMixed.Source :=
  ⟨fun _ => 0, d.lanes, d.data d.ram⟩

/-- Physical RAM and each integer register come from the actual stub result.
Only the unobserved vector state and backing domain come from `d`. -/
def Input.project (d : Input) (t : NativeBootStub.State) : Machine :=
  ⟨fun r => BitVec.ofNat 64 (t.cpu.rd r), d.cfg, d.lanes, d.data (bytes t)⟩

/-- RV64V 1.0 capabilities needed by setup. No initial vl, vtype, vstart,
or enabled bit is required. -/
structure Capable (e : Env) (d : Input) : Prop where
  writableVS : e.writableVS = true
  e64m2 : e.e64m2 = true
  vlen : 128 ≤ d.cfg.vlen

structure Start (file : Artifact.Bytes) (d : Input) (t : NativeBootStub.State) : Prop
    extends Image file where
  run : NativeBootStub.run (stub (place file d.ram)) (NativeBootStub.reset (d.cpu file) d.counter) = some t
  ready : NativeBootStub.Ready (d.cpu file) t

variable {file : Artifact.Bytes} {d : Input} {t : NativeBootStub.State}

/-- The code executed by `run` is the stub fetched from this PT_LOAD. -/
theorem Image.start (img : Image file) (d : Input) : ∃ t, Start file d t := by
  obtain ⟨t,run,ready⟩ := NativeBootStub.boot_correct (d.cpu file) d.counter
  refine ⟨t,img,?_,ready⟩
  rw [img.stub_eq (placed file d.ram)]
  exact run

theorem Start.memory (h : Start file d t) : bytes t = place file d.ram := by
  funext a
  simp only [bytes,h.ready.mem,Input.cpu,view,UInt8.ofNat_toNat]

theorem Start.resident (h : Start file d t) : Resident file (bytes t) := by
  rw [h.memory]; exact placed file d.ram

theorem Start.code_eq (h : Start file d t) :
    code file (bytes t) = Simd.VectorMixed.unpack 4 (file.drop 0x5000) := Boot.code_eq h.resident

/-- Translate any mixed fetch, including stops, to the four bytes at the
actual S-mode entry PC plus its instruction displacement. -/
theorem Start.fetch (h : Start file d t) {i : Nat} {op : Op}
    (hit : fetch (code file (bytes t)) i = some op) :
    t.pc + 4*i + 4 ≤ DIGITS ∧
      Simd.VectorPatch.decode (readLE (bytes t) (t.pc + 4*i) 4) = some op := by
  obtain ⟨_,atWord,decode⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨bound,word⟩ := h.instruction atWord
  rw [h.ready.pc,word]
  exact ⟨bound,decode⟩

private theorem data_frame (h : Start file d t) {p : Nat} (lo : DATA_PA ≤ p) (n : Nat) :
    readLE (bytes t) p n = readLE d.ram p n := by
  rw [h.memory]
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    rw [readLE,readLE,place_outside h.fits (.inr (Nat.le_trans (by decide) lo)),
      ih (Nat.le_succ_of_le lo)]

/-- `Access` covers the static walk of **all eight bytes**. The observed
word is from the caller's RAM before placement, not from a separate heap. -/
theorem Start.word (h : Start file d t) {a : Nat} (mem : Simd.Ram a) :
    Access (t.cpu.rd GP + 8*a) (wordPA a) ∧
    readLE (bytes t) (wordPA a) 8 = readLE d.ram (wordPA a) 8 := by
  rw [h.ready.gp]
  exact ⟨mapped_access mem, data_frame h (NativeMapping.wordPA_bounds mem).1 8⟩

theorem project_rd (d : Input) (t : NativeBootStub.State) (r : Nat) :
    (d.project t).rd r = BitVec.ofNat 64 (t.cpu.rd r) := by
  cases r <;> rfl

theorem Start.gp (h : Start file d t) : (d.project t).rd 3 = BitVec.ofNat 64 GP_VA := by
  rw [project_rd]; exact congrArg (BitVec.ofNat 64) h.ready.gp

theorem Start.bank (h : Start file d t) : (d.project t).bank = fun _ => 0 := by
  funext r
  rw [Machine.bank,project_rd,Simd.VectorPatch.home,h.ready.clear _ r.isLt]
  rfl

theorem Start.data (h : Start file d t) : (d.project t).vec.mem = d.data d.ram := by
  funext a
  change d.data (bytes t) a = _
  unfold Input.data
  split
  · rename_i ok
    rw [ramCells,ramCells,(h.word ok.1).2]
  · rfl

theorem Start.observation (h : Start file d t) : observe (d.project t) = d.source := by
  change Simd.VectorMixed.Source.mk (d.project t).bank ⟨d.lanes,(d.project t).vec.mem⟩ = _
  rw [h.bank,h.data]
  rfl

/-- An exact initial relation. In particular, boot success alone does not
justify the use of vector instructions. -/
theorem Start.entry_iff (h : Start file d t) (e : Env) :
    Entry e 0 (d.project t) ↔ Capable e d := by
  rw [Entry,ite_eq_left rfl]
  exact ⟨fun ⟨a,b,c,_⟩ => ⟨a,b,c⟩, fun ok => ⟨ok.writableVS,ok.e64m2,ok.vlen,h.gp⟩⟩

private theorem status_sites :
    ((boot (RAM + 0x800)).zipIdx.filter fun p =>
        p.1 % 128 == 0x73 && (p.1 >>> 20 == CSR_MSTATUS || p.1 >>> 20 == 0x100)) =
      [(csrrc 0 CSR_MSTATUS 5,20),(csrrs 0 CSR_MSTATUS 5,23)] := by
  decide +kernel

-- Like NativeBootStub.boot_correct, ask the kernel to check conversion
-- on the generated words. Only the two fixed x5 projections are reduced.
open Lean Elab Tactic in
local elab "mask_refl" : tactic => do
  let some (_, lhs, _) := (← instantiateMVars (← getMainTarget)).consumeMData.eq?
    | throwError "expected equality"
  closeMainGoal `mask_refl (← Meta.mkEqRefl lhs)

/-- Check the actual write masks, rather than interpreting the scalar model's
MPP-only MRET update as a fact about VS. Every explicit mstatus/sstatus
access in the fetched M-mode stub is a CSRRC/CSRRS with VS bits 10:9 clear
in its source. Neither instruction enables VS. -/
theorem Start.status_mask (h : Start file d t) {i w : Nat}
    (hit : (stub (place file d.ram))[i]? = some w)
    (sys : w % 128 = 0x73) (status : w >>> 20 = CSR_MSTATUS ∨ w >>> 20 = 0x100) :
    ∃ mask, (w = csrrc 0 CSR_MSTATUS 5 ∧ mask = 0x1000 ∨
             w = csrrs 0 CSR_MSTATUS 5 ∧ mask = 0x800) ∧
      (NativeBootStub.run ((stub (place file d.ram)).take i)
        (NativeBootStub.reset (d.cpu file) d.counter)).map (fun u => u.cpu.rd 5) = some mask ∧
      mask &&& 0x600 = 0 := by
  rw [h.stub_eq (placed file d.ram)] at hit ⊢
  have mem : (w,i) ∈ (boot (RAM + 0x800)).zipIdx :=
    List.mem_of_getElem? (i := i) (by simp only [List.getElem?_zipIdx,hit,Nat.zero_add]; rfl)
  have sites : (w,i) ∈ ((boot (RAM + 0x800)).zipIdx.filter fun p =>
      p.1 % 128 == 0x73 && (p.1 >>> 20 == CSR_MSTATUS || p.1 >>> 20 == 0x100)) := by
    refine List.mem_filter.mpr ⟨mem,?_⟩
    simpa only [sys,beq_self_eq_true,Bool.true_and,Bool.or_eq_true,beq_iff_eq] using status
  rw [status_sites,List.mem_cons,List.mem_singleton] at sites
  rcases sites with first | last
  · cases first
    refine ⟨0x1000,.inl ⟨rfl,rfl⟩,?_,rfl⟩
    mask_refl
  · cases last
    refine ⟨0x800,.inr ⟨rfl,rfl⟩,?_,rfl⟩
    mask_refl

end FormLang.Stage2.ProofVector.Boot
