import FormLang.Architecture.BootIDT

/-! Paired SERVICE task-register and supervisor stack projection. Intel SDM
325462 rev. 084, Vol. 3A §§6.14,7.2. The envelope fixes the linear map.
Project successful LGDT, descriptor stores, LTR and the resume prefix, not
instruction fetch, faulting installation, paging or IRET. The hidden TR base
and the TSS remain available until delivery, with no concurrent writes. -/
namespace FormLang.Architecture.BootTSS
open BootPair BootGate BootInterrupt Backend.X64 Backend.X64.Dispatch
open Sys.KBootPages (le jobCR3 Tenant)

/-- The available 64-bit TSS descriptor occupies two GDT slots. AX, AL and
AH supply the three patched base fields. The high dword is not patched. -/
def loadTR (lg setup desc : ByteArray) : Option Nat := do
  guard (lg == PairedImage.lgdt && setup == PairedImage.taskSetup && desc.size == 22)
  let selector := le setup 32 2
  let gdtr := le lg 3 4
  let descriptor := le desc 18 4 + selector
  guard (gdtr == 0x1010a8 && descriptor == gdtr - 16 && selector % 8 == 0)
  guard (selector + 15 ≤ le desc 16 2)
  guard (le setup 9 4 == descriptor + 2 && le setup 19 4 == descriptor + 4 &&
    le setup 26 4 == descriptor + 7)
  guard (le desc 0 2 ≥ 103 && le desc 5 2 == 0x89 && le desc 12 4 == 0)
  let eax := le setup 1 4
  let shifted := eax / 65536
  return eax % 65536 + 65536 * (shifted % 256) + 2^24 * (shifted / 256 % 256) +
    2^32 * le desc 8 4

def task (b : ByteArray) := loadTR (b.extract 0x1012 0x1019)
  (b.extract 0x1058 0x107d) (b.extract 0x2098 0x20ae)

theorem installed {b : ByteArray} (cert : PairedImage.accept b = true) :
    task b = some 0x1010c0 := by
  obtain ⟨lg,setup,desc,_,_⟩ := PairedImage.task_sites cert
  rw [task,lg,setup,desc]; decide +kernel

structure Resume where
  job : Nat
  root : Nat
  rsp0 : Nat
  restore : Nat
  deriving DecidableEq

/-- MOV current, load job CR3, LEA TOP, store RSP at TR.base+4, SUB FRAME.
The root is read at its actual image location, not supplied by the caller. -/
def resumeAt (b : ByteArray) (job : Nat) : Option Resume := do
  let tr ← task b
  let code := b.extract 0x1337 0x135c
  guard (code == PairedImage.resumeSetup && le code 4 4 == current)
  guard (le code 26 4 == tr + 4)
  let top := job + le code 18 4
  let bytes := le code 33 4
  guard (top % 16 == 0 && bytes ≤ top)
  return ⟨job,BootCacheWalk.byteImageMem b (job + le code 11 1),top,top-bytes⟩

def tenant (i : Bool) := if i then Tenant.b else Tenant.a

def planned (b : ByteArray) (i : Bool) : Resume :=
  ⟨token i,jobCR3 b (tenant i),token i+16384,frame i⟩

theorem selected_of_sites {b : ByteArray} (tr : task b = some 0x1010c0)
    (code : b.extract 0x1337 0x135c = PairedImage.resumeSetup) (i : Bool) :
    resumeAt b (token i) = some (planned b i) := by
  unfold resumeAt
  rw [tr,code]
  have read : BootCacheWalk.byteImageMem b (token i + le PairedImage.resumeSetup 11 1) =
      jobCR3 b (tenant i) := by cases i <;> rfl
  simp only [read]
  cases i <;> rfl

theorem selected {b : ByteArray} (cert : PairedImage.accept b = true) (i : Bool) :
    resumeAt b (token i) = some (planned b i) :=
  selected_of_sites (installed cert) (PairedImage.task_sites cert).2.2.2.2 i

/-- Repeated resumption overwrites RSP0, independently of the previous job. -/
def setStack (r : Resume) (u : Sys.X86Trap.St) : Sys.X86Trap.St :=
  {u with rsp0 := r.rsp0 / 8}

theorem stack {b : ByteArray} (cert : PairedImage.accept b = true) {i : Bool} {r : Resume}
    (run : resumeAt b (token i) = some r) (u : Sys.X86Trap.St) :
    8*(setStack r u).rsp0 = token i+16384 ∧ r.restore = frame i ∧
    r.root = Sys.KBootPages.root (tenant i) * 4096 ∧ r.job = token i := by
  rw [selected cert] at run
  cases run
  have ok := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp cert).1).1
  simp only [Sys.KBootPages.accept,Bool.and_eq_true,List.all_eq_true,beq_iff_eq] at ok
  refine ⟨?_,rfl,ok.2 _ (by cases i <;> simp [tenant]),rfl⟩
  change 8*((token i+16384)/8) = token i+16384
  cases i <;> decide

def launch (b : ByteArray) : Option Resume := do
  let code := b.extract 0x111b 0x1125
  guard (code == PairedImage.firstJob && 0x100125 + le code 6 4 == BootCallSite.service.resumePC)
  resumeAt b (le code 1 4)

theorem launched {b : ByteArray} (cert : PairedImage.accept b = true) :
    launch b = some (planned b false) := by
  unfold launch
  rw [(PairedImage.task_sites cert).2.2.2.1]
  have ok : (PairedImage.firstJob == PairedImage.firstJob && 0x100125 + le PairedImage.firstJob 6 4 == BootCallSite.service.resumePC) = true := by decide +kernel
  simp only [ok, show le PairedImage.firstJob 1 4 = token false by decide +kernel]
  rw [selected cert false]; rfl

/-- The successful MOV [tss+4],RSP overwrites exactly one eight-byte
little-endian range. The TSS is not an aligned array of native words. -/
def writeStack (bytes : Nat → UInt8) (tr : Nat) (r : Resume) : Nat → UInt8 :=
  fun a => if tr+4 ≤ a ∧ a < tr+12 then UInt8.ofNat (r.rsp0 / 256^(a-(tr+4))) else bytes a

theorem write_frame (bytes : Nat → UInt8) (tr : Nat) (r : Resume) (a : Nat)
    (away : a < tr+4 ∨ tr+12 ≤ a) : writeStack bytes tr r a = bytes a :=
  ite_eq_right (by omega)

private theorem readback (bytes : Nat → UInt8) (tr : Nat) (r : Resume) :
    BootByteWalk.word (writeStack bytes tr r) (tr+4) = r.rsp0 % 2^64 := by
  have inside (j : Nat) (lt : j < 8) : writeStack bytes tr r (tr+4+j) =
      UInt8.ofNat (r.rsp0 / 256^j) := by
    rw [writeStack,ite_eq_left (by omega),Nat.add_sub_cancel_left]
  have chunk (k j : Nat) (le : j+k ≤ 8) :
      BootByteWalk.readLE (writeStack bytes tr r) (tr+4+j) k = r.rsp0 / 256^j % 256^k := by
    induction k generalizing j with
    | zero => simp [BootByteWalk.readLE,Nat.mod_one]
    | succ k ih =>
      rw [BootByteWalk.readLE,inside j (by omega),Nat.add_assoc,ih (j+1) (by omega),
        Nat.pow_succ 256 j,← Nat.div_div_eq_div_mul,UInt8.toNat_ofNat',show 256^(k+1) = 256 * 256^k from Nat.pow_succ']
      exact Nat.mod_mul.symm
  exact (chunk 8 0 (by decide)).trans (by simp)

def fromBytes (bytes : Nat → UInt8) (tr : Nat) (u : Sys.X86Trap.St) : Sys.X86Trap.St :=
  {u with rsp0 := BootByteWalk.word bytes (tr+4) / 8}

theorem planned_readback (b : ByteArray) (i : Bool) (bytes : Nat → UInt8) (u : Sys.X86Trap.St) :
    fromBytes (writeStack bytes 0x1010c0 (planned b i)) 0x1010c0 u = setStack (planned b i) u := by
  have fits : (planned b i).rsp0 < 2^64 := by
    change token i+16384 < 2^64
    cases i <;> decide
  rw [fromBytes,readback,Nat.mod_eq_of_lt fits]; rfl

theorem resume_stack {b : ByteArray} (cert : PairedImage.accept b = true) (i : Bool)
    (bytes : Nat → UInt8) (u : Sys.X86Trap.St) {r : Resume}
    (run : resumeAt b (token i) = some r) :
    fromBytes (writeStack bytes 0x1010c0 r) 0x1010c0 u = setStack r u ∧
    8*(setStack r u).rsp0 = token i+16384 ∧ r.restore = frame i ∧
    r.root = Sys.KBootPages.root (tenant i) * 4096 ∧ r.job = token i := by
  refine ⟨?_,stack cert run u⟩
  rw [selected cert] at run
  cases run
  exact planned_readback b i bytes u

/-- Neither a chosen IDT target nor the supervisor stack pointer is an input.
The saved user CS, delivery environment and hook assumptions are explicit. -/
theorem first {b : ByteArray} (cert : PairedImage.accept b = true)
    (g : Gate) (u : Sys.X86Trap.St) (cs : u.cs = 0x23)
    (gf : Nat → Nat) (trace service : Hook) :
    let s := BootImageEntry.prepare b
    let k := keep (vector g) (s.m.mem (token false+40)) (valid u.ss (8*u.rsp) u.rip)
    ∃ tr r x y, task b = some tr ∧ launch b = some r ∧
      BootIDT.invoke b (vector g) (BootIDT.userInt g) s false (fromBytes (writeStack (BootByteWalk.segment b) tr r) tr u) gf = some x ∧
      handler trace service x = some y ∧
      let a := BootCallSite.issue BootCallSite.service y
      abi (Low.view a) false k ∧ Low.WrappedEntry a ∧
      Hardware.SysVLeaf.entry (proj a (UInt64.ofNat BootCallSite.service.callee)) ∧
      ∀ j, (Low.view a).mem (slot j) = token j := by
  intro s k
  have top := (stack cert (selected cert false) u).1
  obtain ⟨x,y,ev,ok,post⟩ := BootIDT.first cert g (setStack (planned b false) u) cs top gf trace service
  refine ⟨_,_,x,y,installed cert,launched cert,?_,ok,post⟩
  rw [(resume_stack cert false (BootByteWalk.segment b) u (selected cert false)).1]
  exact ev

end FormLang.Architecture.BootTSS
