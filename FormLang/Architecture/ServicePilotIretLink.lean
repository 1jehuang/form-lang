import FormLang.Architecture.ServicePilotReadyDerive

/-! Linking `ServicePilotReadyDerive.entered` to the checked supervisor bytes.

`entered k rs` sets `cpl := 3` by hand after `movCr3 rs`, and
`ServicePilotReadyDerive.supervisor` constructs the CR3 source register. This
file replaces both with a local, file-private step model of the checked
supervisor path, without changing `X86.Insn`:

* publish (`ServicePilotEnter.code`, offset `0x4fc`): `MOV EAX, imm32`, then the
  `JMP rel32` at `0x501` whose target is `0x100337` (file `0x1337`);
* `resumeSetup` (`PairedImage`, file `0x1337`): `MOV [abs32], RAX`,
  `MOV RCX, [RAX+8]`, `MOV CR3, RCX`, `LEA RSP, [RAX+disp32]`,
  `MOV [abs32], RSP`, `SUB RSP, imm32`;
* `restoreBytes` (file `0x135c`): segment reset, 15 POPs, `ADD RSP, 16`, `IRETQ`.

`supervisorPath b raw k` *decodes* the immediates, ModRM register fields and
displacement from the image bytes, reads the CR3 source word from the
byte-addressed XSt memory `raw`, executes the real `X86.step (.movCr3 src)`,
and performs a local IRET privilege drop (`iret`): pop RIP/CS/RFLAGS/RSP/SS
from `raw` at the decoded stack pointer, set `cpl := CS % 4`, leave CR3, TLB,
PSC, memory and all other `MSt` fields unchanged.

Main results:
* `sites`: the decoded fields from an accepted image and checked enter code.
* `path_entered`: over the frame built by `ServicePilotFrame.build`, the path
  is `some (entered k' 1, ⟨entry q, 0x23, 0x202, 0x205000, 0x1b⟩)` with `k'`
  holding `jobCR3 b .a` in RCX *because* that is the job record word
  `token false + 8` of the memory (premise `record`), not by construction.
* `path_ready`: the resulting state is `Ready b .a`.
* `pilot_path`: instance for `ServicePilotReadyDerive.supervisor` over byte tables.
* `refines_word`, `stores_off_tables`: XSt byte memory vs `MSt.mem` through
  `tableWordView` on table frames, preserved by the two supervisor stores.

Still unmodeled (named exactly): the GPR restore of `restoreBytes` is not put
into `MSt.reg` (it is covered on `St` by `ServicePilotFrame.restore`); segment
reset, descriptor/canonical checks of IRETQ and the TSS RSP0 semantics of the
`MOV [0x1010c4], RSP` store are not modeled (the store is applied to `raw`
only); `MSt.mem` is not updated by the two supervisor stores (proved not to hit
table frames); the premise `record` (job record word in the pilot memory at
`token false + 8`) is not derived from `ServiceLoaded.Result`; only tenant A
(`token false`) is linked, since the checked publish loads `token false`. -/
namespace FormLang.Architecture.ServicePilotIretLink
open X86 Sys.KBootPages BootCacheLive BootCacheWalk ServicePilotTlb
open Backend.X64 ServicePilotFrame
open BootPair (token)

/-- One byte of a slice as a number. -/
def byte (c : ByteArray) (i : Nat) : Nat := le c i 1

/-- `MOV r64, [base + disp8]`: REX.W `8B /r`, mod `01`, no SIB.
Returns (destination, base, disp8). -/
def decodeLoad (c : ByteArray) (pc : Nat) : Option (Nat × Nat × Nat) :=
  let m := byte c (pc+2)
  if byte c pc = 0x48 ∧ byte c (pc+1) = 0x8b ∧ m / 64 = 1 ∧ m % 8 ≠ 4 then
    some (m / 8 % 8, m % 8, byte c (pc+3)) else none

/-- `MOV CR3, r64`: `0F 22 /r` with mod `11` and reg `3`. Returns the source. -/
def decodeMovCr3 (c : ByteArray) (pc : Nat) : Option Nat :=
  let m := byte c (pc+2)
  if byte c pc = 0x0f ∧ byte c (pc+1) = 0x22 ∧ m / 8 = 0x1b then some (m % 8) else none

def resumeAt (b : ByteArray) := b.extract 0x1337 0x135c
def restoreAt (b : ByteArray) := b.extract 0x135c 0x1383

/-- User state popped by IRETQ. -/
structure User where
  rip : Nat
  cs : Nat
  rflags : Nat
  rsp : Nat
  ss : Nat
deriving DecidableEq

/-- Local IRETQ privilege drop: pop the five frame words of byte-addressed
memory `raw` at `sp`; new CPL is the RPL of CS. Nothing else changes. -/
def iret (raw : Nat → Nat) (sp : Nat) (k : MSt) : MSt × User :=
  ({k with cpl := raw (sp+8) % 4}, ⟨raw sp, raw (sp+8), raw (sp+16), raw (sp+24), raw (sp+32)⟩)

/-- Number of POPs in `restoreBytes` before `ADD RSP, imm8`. -/
def pops : Nat := 15

/-- The checked supervisor path from the publish `MOV EAX` to IRETQ. -/
def supervisorPath (b : ByteArray) (raw : Nat → Nat) (k : MSt) : Option (MSt × User) := do
  let e := ServicePilotEnter.code b
  let c := resumeAt b
  let rax := ServicePilotEnter.imm e 0x4fd
  let raw1 := upd raw (le c 4 4) rax
  let (dst, base, disp) ← decodeLoad c 8
  let regs := upd k.reg 0 rax
  let k1 : MSt := {k with reg := upd regs dst (raw1 (regs base + disp))}
  let src ← decodeMovCr3 c 12
  let k2 := (step (.movCr3 src) k1).1
  let sp0 := rax + le c 18 4
  let raw2 := upd raw1 (le c 26 4) sp0
  let sp := sp0 - le c 33 4 + 8 * pops + byte (restoreAt b) 36
  pure (iret raw2 sp k2)

set_option maxRecDepth 8000 in
/-- Exact bytes and decoded fields of the path in a checked image. -/
theorem sites {b : ByteArray} (cert : PairedImage.accept b = true) (ok : ServicePilotEnter.check b) :
    let e := ServicePilotEnter.code b
    let c := resumeAt b
    let r := restoreAt b
    ServicePilotEnter.imm e 0x4fc 1 = 0xb8 ∧ ServicePilotEnter.imm e 0x4fd = token false ∧
    ServicePilotEnter.imm e 0x501 1 = 0xe9 ∧ 0x100506 + ServicePilotEnter.imm e 0x502 = 2^32 + 0x100337 ∧
    [0,1,2,3].map (byte c) = [0x48,0x89,0x04,0x25] ∧ le c 4 4 = 0x101128 ∧
    decodeLoad c 8 = some (1, 0, 8) ∧ decodeMovCr3 c 12 = some 1 ∧
    [15,16,17].map (byte c) = [0x48,0x8d,0xa0] ∧ le c 18 4 = 0x4000 ∧
    [22,23,24,25].map (byte c) = [0x48,0x89,0x24,0x25] ∧ le c 26 4 = 0x1010c4 ∧
    [30,31,32].map (byte c) = [0x48,0x81,0xec] ∧ le c 33 4 = 0xb0 ∧
    (List.range 29).map (fun i => byte r (10 + i)) =
      [0x41,0x5f,0x41,0x5e,0x41,0x5d,0x41,0x5c,0x41,0x5b,0x41,0x5a,0x41,0x59,0x41,0x58,
       0x5d,0x5f,0x5e,0x5a,0x59,0x5b,0x58,0x48,0x83,0xc4,0x10,0x48,0xcf] := by
  have pub := ServicePilotEnter.publish ok
  obtain ⟨-,-,-,-,res⟩ := PairedImage.task_sites cert
  have rst := PairedImage.restore_site cert
  simp only [resumeAt, restoreAt, res, rst]
  rw [show ServicePilotEnter.code b = ServicePilotEnter.bytes from beq_iff_eq.mp ok] at pub ⊢
  refine ⟨by decide +kernel, pub.2.2.2.1, by decide +kernel, pub.2.2.2.2.2.2, ?_⟩
  decide +kernel

/-- The job record word at `token false + 8` of the image is `jobCR3 b .a`. -/
theorem record_root (b : ByteArray) : byteImageMem b (token false + 8) = jobCR3 b .a := rfl

theorem jobCR3_small {b : ByteArray} (cert : accept b = true) (t : Tenant) : jobCR3 b t < 2^63 := by
  have c := cert
  simp only [accept, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at c
  rw [c.2 t (by cases t <;> simp)]; cases t <;> decide

theorem kboot {b : ByteArray} (cert : PairedImage.accept b = true) : accept b = true := by
  simp only [PairedImage.accept, Bool.and_eq_true] at cert; exact cert.1.1

/-- Supervisor state at the CR3 load: RAX from publish, RCX the loaded word. -/
def loaded (b : ByteArray) (k : MSt) : MSt :=
  {k with reg := upd (upd k.reg 0 (token false)) 1 (jobCR3 b .a)}

/-- General form: any byte memory whose job record word holds `jobCR3 b .a`
and whose IRET slots hold `w`. -/
theorem path_raw {b : ByteArray} (cert : PairedImage.accept b = true)
    (ok : ServicePilotEnter.check b) (raw : Nat → Nat) (k : MSt) (w : Nat → Nat)
    (record : raw (token false + 8) = jobCR3 b .a)
    (slot : ∀ i, 17 ≤ i → i < 22 → raw (BootInterrupt.frame false + 8*i) = w i)
    (cs : w 18 % 4 = 3) :
    supervisorPath b raw k =
      some (ServicePilotReadyDerive.entered (loaded b k) 1, ⟨w 17, w 18, w 19, w 20, w 21⟩) := by
  obtain ⟨-,rax,-,-,-,st,ld,mv,-,lea,-,tss,-,sub,-⟩ := sites cert ok
  have add : byte (restoreAt b) 36 = 0x10 := by
    obtain ⟨-,-,-,-,-,-,-,-,-,-,-,-,-,-,r⟩ := sites cert ok
    have := congrArg (·[26]?) r
    simpa using this
  have fr : BootInterrupt.frame false = 0x10cf50 := by decide
  have tk : token false = 0x109000 := rfl
  have s17 := slot 17 (by omega) (by omega)
  have s18 := slot 18 (by omega) (by omega)
  have s19 := slot 19 (by omega) (by omega)
  have s20 := slot 20 (by omega) (by omega)
  have s21 := slot 21 (by omega) (by omega)
  rw [fr] at s17 s18 s19 s20 s21
  rw [tk] at rax record
  simp only [supervisorPath, rax, st, ld, mv, lea, tss, sub, add, pops, Option.bind_eq_bind,
    Option.bind, Option.pure_def, iret]
  have r1 : (if (1085440 + 8 = 1052968) then 1085440 else raw (1085440 + 8)) = jobCR3 b .a := by
    rw [ite_eq_right (by decide), record]
  have sp : 1085440 + 16384 - 176 + 8 * 15 + 16 = 1101648 + 8*17 := by decide
  simp only [upd, ite_true, r1, sp]
  simp only [Nat.reduceAdd, Nat.reduceMul] at s17 s18 s19 s20 s21 ⊢
  simp only [Nat.reduceEqDiff, ite_false, s17, s18, s19, s20, s21, cs]
  rfl

/-- Over the frame of `ServicePilotFrame.build`: the composed modeled steps are
`entered` of the loaded state, IRET pops the checked frame, and the CR3 source
is the memory word read at the decoded address. -/
theorem path_entered {b : ByteArray} (cert : PairedImage.accept b = true)
    (ok : ServicePilotEnter.check b) (x : XSt) (q : Request) (k : MSt)
    (record : (build x q).m.mem (token false + 8) = byteImageMem b (token false + 8)) :
    supervisorPath b (build x q).m.mem k =
      some (ServicePilotReadyDerive.entered (loaded b k) 1, ⟨entry q, 0x23, 0x202, 0x205000, 0x1b⟩) :=
  path_raw cert ok _ k (word q) record (fun i _ hi => slots x q i hi) (by simp [word])

/-- The state produced by the checked path is `Ready b .a`, with CR3 equal to
`jobCR3 b .a` and CPL 3. Caches: only `NoGlobalUser` and the table agreement. -/
theorem path_ready {b : ByteArray} (cert : PairedImage.accept b = true)
    (ok : ServicePilotEnter.check b) (raw : Nat → Nat) (k : MSt) (w : Nat → Nat)
    (record : raw (token false + 8) = jobCR3 b .a)
    (slot : ∀ i, 17 ≤ i → i < 22 → raw (BootInterrupt.frame false + 8*i) = w i)
    (cs : w 18 % 4 = 3) (tables : Tables b k.mem) (g : BootCache.NoGlobalUser k) :
    ∃ s u, supervisorPath b raw k = some (s, u) ∧ Ready b .a s ∧ s.cr3 = jobCR3 b .a ∧
      s.cpl = 3 ∧ s.mem = k.mem := by
  refine ⟨_, _, path_raw cert ok raw k w record slot cs, ?_, ?_, rfl, rfl⟩
  · exact ServicePilotReadyDerive.entered_ready (kboot cert) tables g (by simp [loaded, upd])
  · show (loaded b k).reg 1 % 2^63 = _
    simp only [loaded, upd, ite_true]
    exact Nat.mod_eq_of_lt (jobCR3_small (kboot cert) .a)

/-- Refinement of byte-addressed XSt memory to word-indexed `MSt.mem` via
`tableWordView`: every aligned byte address `pa` is the word at frame
`pa / 4096`, index `pa % 4096 / 8`. -/
theorem refines_word (raw : Nat → Nat) (pa : Nat) (aligned : pa % 8 = 0) :
    tableWordView raw (pa / 4096 * 4096 + pa % 4096 / 8) = raw pa := by
  unfold tableWordView
  congr 1; omega

/-- The two supervisor stores of the path (`0x101128`, `0x1010c4`) touch no
table frame, so `tableWordView` agrees on every table word before and after. -/
theorem stores_off_tables (raw : Nat → Nat) (v₁ v₂ : Nat) (t : Tenant) (l i : Nat)
    (hl : l < 4) (hi : i < 512) :
    tableWordView (upd (upd raw 0x101128 v₁) 0x1010c4 v₂) ((Sys.KBootPages.root t + l) * 4096 + i) =
      tableWordView raw ((Sys.KBootPages.root t + l) * 4096 + i) := by
  have lo : 259 ≤ Sys.KBootPages.root t := by cases t <;> decide
  unfold tableWordView upd
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]

/-- Pilot instance: the supervisor state over `tableWordView raw` with byte
tables reaches `Ready b .a` through the checked path. -/
theorem pilot_path {b : ByteArray} (cert : PairedImage.accept b = true)
    (ok : ServicePilotEnter.check b) (x : XSt) (q : Request)
    (record : (build x q).m.mem (token false + 8) = jobCR3 b .a)
    (bytes : ServicePilotTableBridge.ByteTables b (build x q).m.mem) :
    let k := ServicePilotReadyDerive.supervisor b (build x q).m.mem .a
    ∃ s, supervisorPath b (build x q).m.mem k =
        some (s, ⟨entry q, 0x23, 0x202, 0x205000, 0x1b⟩) ∧
      s = ServicePilotReadyDerive.entered (loaded b k) 1 ∧ Ready b .a s := by
  intro k
  refine ⟨_, path_entered cert ok x q k (record.trans (record_root b).symm), rfl, ?_⟩
  exact ServicePilotReadyDerive.entered_ready (kboot cert)
    (ServicePilotReadyDerive.supervisor_ready (kboot cert) bytes .a).live.tables
    (fun _ _ h => nomatch h) (by simp [loaded, upd])

end FormLang.Architecture.ServicePilotIretLink
