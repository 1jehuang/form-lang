import FormLang.Architecture.ServicePilotXlateBridge
import FormLang.Architecture.ServicePilotPublishB

/-! Tenant A `Ready` from pilot-only byte checks.

Facts (evaluated outside the kernel, recorded here as context, not proved):
the real `pilot.elf` passes `ServicePilotEnter.check` and
`ServicePilotPublishB.check` but `ServiceCapstone.check = none`; the staged
paired image (`X64ShippedAccept.staged`) is the reverse. Every theorem that
assumes `ServiceCapstone.check b = some u` together with a pilot check is
therefore vacuous for both known images.

On `¬ (ServiceCapstone.check b = some u ∧ ServicePilotEnter.check b)`: this is
*not* provable. No byte pinned by `ServiceCapstone.check` (the
`PairedImage.blocks`, `Receipt.spans`, `Guest.Shim` region at 0x19000, the
table/job words) lies in the Enter slice `0x140f..0x1506`, and `#eval` shows
`staged` with `ServicePilotEnter.bytes` copied to 0x140f passes both checks.
So the Capstone+Enter theorems are consistent, just vacuous for known images.
Capstone+PublishB is refuted in the kernel (`capstone_excludes_publish`,
from `ServicePilotPublishB.paired_excludes`).

Pilot-only premise `check b`: Enter and PublishB slices, the
`Sys.KBootPages.accept` byte certificate (the pilot passes it), and the two
shared resume/restore slices `0x1337..0x1383` (`PairedImage.resumeSetup`,
`PairedImage.restoreBytes`; the pilot passes these blocks). Every component is
a pure byte check of the ELF. No `ServiceCapstone`/`PairedImage.accept`.

Loader premise `Loaded b x`: the supervisor memory `x` agrees with the cold
image `byteImageMem b` on the 2*4*512 table cells and on the tenant-A job
record word `token false + 8`. Under `check b` and `Loaded b x`:
* `pages`, `byteTables`, `frame_tables`: `Sys.KBootPages.accept b` and
  `ByteTables b (build x q).m.mem`;
* `sites`/`path_raw`/`path_ready`: the IretLink path without `PairedImage.accept`;
* `ready`: tenant A `Ready` after the supervisor path with all 15 restored
  GPRs equal to `ServicePilotFrame.arg q`;
* `ready_live`: the same over `restoreL` (POPs read at the live `X86.xlate`
  translation after `MOV CR3`), and `ready_phys` over `restoreX`;
* `loaded_cold`: the loader premise holds for the cold image memory of any `b`.

Not done: a kernel-checked embedded witness for `check` (`#eval` shows the
real `pilot.elf` passes it, `X64ShippedAccept.staged` does not). -/
namespace FormLang.Architecture.ServicePilotOnly
open Backend.X64 X86 Sys.KBootPages BootCacheLive BootCacheWalk ServicePilotTlb
  ServicePilotFrame ServicePilotIretLink ServicePilotTableBridge ServicePilotGprRestore
open BootPair (token)
open BootInterrupt (regs frame)

/-- The pilot-only byte check. -/
def check (b : ByteArray) : Bool :=
  ServicePilotEnter.check b && ServicePilotPublishB.check b && Sys.KBootPages.accept b &&
    b.extract 0x1337 0x135c == PairedImage.resumeSetup &&
    b.extract 0x135c 0x1383 == PairedImage.restoreBytes

section Parts
variable {b : ByteArray} (ok : check b = true)
include ok

theorem enter : ServicePilotEnter.check b := by
  simp only [check, Bool.and_eq_true] at ok; exact ok.1.1.1.1
theorem publishB : ServicePilotPublishB.check b := by
  simp only [check, Bool.and_eq_true] at ok; exact ok.1.1.1.2
theorem pages : Sys.KBootPages.accept b = true := by
  simp only [check, Bool.and_eq_true] at ok; exact ok.1.1.2
theorem resume : b.extract 0x1337 0x135c = PairedImage.resumeSetup := by
  simp only [check, Bool.and_eq_true] at ok; exact beq_iff_eq.mp ok.1.2
theorem restore : b.extract 0x135c 0x1383 = PairedImage.restoreBytes := by
  simp only [check, Bool.and_eq_true] at ok; exact beq_iff_eq.mp ok.2

end Parts

/-- Capstone and the pilot call-site check are jointly unsatisfiable. -/
theorem capstone_excludes_publish {b : ServiceCertificate.Image} {u : Receipt.Bytes}
    (h : ServiceCapstone.check b = some u) : ¬ ServicePilotPublishB.check b :=
  ServicePilotPublishB.paired_excludes (ServicePilotReadyClose.paired h)

/-- Hence `check` never holds together with `ServiceCapstone.check`. -/
theorem capstone_excludes {b : ServiceCertificate.Image} {u : Receipt.Bytes}
    (h : ServiceCapstone.check b = some u) : check b = false := by
  cases e : check b
  · rfl
  · exact absurd (publishB e) (capstone_excludes_publish h)

/-- Loader facts: table cells and the tenant-A record word come from the image. -/
def Loaded (b : ByteArray) (x : XSt) : Prop :=
  (∀ a, ServicePilotTableRun.Cell a → x.m.mem a = byteImageMem b a) ∧
    x.m.mem (token false + 8) = byteImageMem b (token false + 8)

/-- The cold image load satisfies the loader premise. -/
theorem loaded_cold (b : ByteArray) (x : XSt) (h : x.m.mem = byteImageMem b) : Loaded b x :=
  ⟨fun a _ => by rw [h], by rw [h]⟩

theorem byteTables {b : ByteArray} {x : XSt} (l : Loaded b x) : ByteTables b x.m.mem :=
  ServicePilotTableRun.transport (byteTables_image b) l.1

theorem frame_tables {b : ByteArray} {x : XSt} (l : Loaded b x) (q : Request)
    (small : q.count ≤ 256) : ByteTables b (build x q).m.mem :=
  ServicePilotRecordLink.build_tables x q small (byteTables l)

theorem frame_record {b : ByteArray} {x : XSt} (l : Loaded b x) (q : Request)
    (small : q.count ≤ 256) : (build x q).m.mem (token false + 8) = jobCR3 b .a :=
  (ServicePilotRecordLink.build_record x q small false).trans (l.2.trans (record_root b))

set_option maxRecDepth 8000 in
/-- `ServicePilotIretLink.sites` from pilot-only checks. -/
theorem sites {b : ByteArray} (ok : check b = true) :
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
  have en := enter ok
  have pub := ServicePilotEnter.publish en
  simp only [resumeAt, restoreAt, resume ok, restore ok]
  rw [show ServicePilotEnter.code b = ServicePilotEnter.bytes from beq_iff_eq.mp en] at pub ⊢
  refine ⟨by decide +kernel, pub.2.2.2.1, by decide +kernel, pub.2.2.2.2.2.2, ?_⟩
  decide +kernel

/-- `ServicePilotIretLink.path_raw` from pilot-only checks. -/
theorem path_raw {b : ByteArray} (ok : check b = true) (raw : Nat → Nat) (k : MSt) (w : Nat → Nat)
    (record : raw (token false + 8) = jobCR3 b .a)
    (slot : ∀ i, 17 ≤ i → i < 22 → raw (BootInterrupt.frame false + 8*i) = w i)
    (cs : w 18 % 4 = 3) :
    supervisorPath b raw k =
      some (ServicePilotReadyDerive.entered (loaded b k) 1, ⟨w 17, w 18, w 19, w 20, w 21⟩) := by
  obtain ⟨-,rax,-,-,-,st,ld,mv,-,lea,-,tss,-,sub,-⟩ := sites ok
  have add : byte (restoreAt b) 36 = 0x10 := by
    obtain ⟨-,-,-,-,-,-,-,-,-,-,-,-,-,-,r⟩ := sites ok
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
  simp only [supervisorPath, rax, st, ld, mv, lea, tss, sub, add, ServicePilotIretLink.pops, Option.bind_eq_bind,
    Option.bind, Option.pure_def, iret]
  have r1 : (if (1085440 + 8 = 1052968) then 1085440 else raw (1085440 + 8)) = jobCR3 b .a := by
    rw [ite_eq_right (by decide), record]
  have sp : 1085440 + 16384 - 176 + 8 * 15 + 16 = 1101648 + 8*17 := by decide
  simp only [upd, ite_true, r1, sp]
  simp only [Nat.reduceAdd, Nat.reduceMul] at s17 s18 s19 s20 s21 ⊢
  simp only [Nat.reduceEqDiff, ite_false, s17, s18, s19, s20, s21, cs]
  rfl

/-- `ServicePilotIretLink.path_ready` from pilot-only checks. -/
theorem path_ready {b : ByteArray} (ok : check b = true) (raw : Nat → Nat) (k : MSt)
    (w : Nat → Nat) (record : raw (token false + 8) = jobCR3 b .a)
    (slot : ∀ i, 17 ≤ i → i < 22 → raw (BootInterrupt.frame false + 8*i) = w i)
    (cs : w 18 % 4 = 3) (tables : Tables b k.mem) (g : BootCache.NoGlobalUser k) :
    ∃ s u, supervisorPath b raw k = some (s, u) ∧ Ready b .a s ∧ s.cr3 = jobCR3 b .a ∧
      s.cpl = 3 ∧ s.mem = k.mem := by
  refine ⟨_, _, path_raw ok raw k w record slot cs, ?_, ?_, rfl, rfl⟩
  · exact ServicePilotReadyDerive.entered_ready (pages ok) tables g (by simp [loaded, upd])
  · show (loaded b k).reg 1 % 2^63 = _
    simp only [loaded, upd, ite_true]
    exact Nat.mod_eq_of_lt (jobCR3_small (pages ok) .a)

/-- Tenant A `Ready` after the checked supervisor path over the pilot frame,
without the GPR restore (`ServicePilotReadyClose.ready`, pilot-only). -/
theorem path_ready_frame {b : ByteArray} (ok : check b = true) {x : XSt} (l : Loaded b x)
    (q : Request) (small : q.count ≤ 256) :
    let k := ServicePilotReadyDerive.supervisor b (build x q).m.mem .a
    ∃ s u, supervisorPath b (build x q).m.mem k = some (s, u) ∧ Ready b .a s ∧
      s.cr3 = jobCR3 b .a ∧ s.cpl = 3 ∧ s.mem = k.mem :=
  path_ready ok _ _ (ServicePilotFrame.word q) (frame_record l q small)
    (fun i _ hi => slots x q i hi) (by simp [ServicePilotFrame.word])
    (ServicePilotReadyClose.supervisor_tables (frame_tables l q small) .a)
    (ServicePilotReadyClose.supervisor_noGlobal _ .a)

/-- `ServicePilotGprRestore.ready` under pilot-only premises: tenant A `Ready`
with all 15 GPRs restored from the frame. -/
theorem ready {b : ByteArray} (ok : check b = true) {x : XSt} (l : Loaded b x)
    (q : Request) (small : q.count ≤ 256) :
    let k := ServicePilotReadyDerive.supervisor b (build x q).m.mem .a
    ∃ s u, restorePath b (build x q).m.mem k = some (s, u) ∧ Ready b .a s ∧
      s.cr3 = jobCR3 b .a ∧ s.cpl = 3 ∧ s.mem = k.mem ∧
      (∀ r ∈ regs, s.reg r = arg q r) ∧
      s.reg 7 = q.tag ∧ s.reg 6 = Placement.dataVA .a / 8 ∧ s.reg 2 = q.count ∧
      s.reg 1 = q.count := by
  dsimp only
  obtain ⟨s, u, h, r, c, lv, m⟩ := path_ready_frame ok l q small
  have g := popped x q s.reg
  refine ⟨{s with reg := popAt (build x q).m.mem (frame false) regs.reverse 0 s.reg}, u,
    by simp only [restorePath, h, Option.map_some], ready_withReg r _, c, lv, m, g,
    ?_, ?_, ?_, ?_⟩
  all_goals
    simp only [g 7 (by rw [mem]; simp), g 6 (by rw [mem]; simp), g 2 (by rw [mem]; simp),
      g 1 (by rw [mem]; simp), arg]
    simp

/-- `ready` with POPs read through `ServicePilotPopXlate.phys b .a`. -/
theorem ready_phys {b : ByteArray} (ok : check b = true) {x : XSt} (l : Loaded b x)
    (q : Request) (small : q.count ≤ 256) :
    let k := ServicePilotReadyDerive.supervisor b (build x q).m.mem .a
    ∃ s u, ServicePilotPopXlate.restoreX b (build x q).m.mem k = some (s, u) ∧ Ready b .a s ∧
      s.cr3 = jobCR3 b .a ∧ s.cpl = 3 ∧ s.mem = k.mem ∧
      (∀ r ∈ regs, s.reg r = arg q r) ∧
      s.reg 7 = q.tag ∧ s.reg 6 = Placement.dataVA .a / 8 ∧ s.reg 2 = q.count ∧
      s.reg 1 = q.count := by
  dsimp only
  rw [ServicePilotPopXlate.restoreX_eq (pages ok)]
  exact ready ok l q small

/-- `ServicePilotXlateBridge.ready` under pilot-only premises: POPs read at the
live `X86.xlate` translation after `MOV CR3, jobCR3 b .a`. -/
theorem ready_live {b : ByteArray} (ok : check b = true) {x : XSt} (l : Loaded b x)
    (q : Request) (small : q.count ≤ 256) (r : Nat) :
    let k := ServicePilotReadyDerive.supervisor b (build x q).m.mem .a
    ∃ s u, ServicePilotXlateBridge.restoreL b (build x q).m.mem r k = some (s, u) ∧
      Ready b .a s ∧ s.cr3 = jobCR3 b .a ∧ s.cpl = 3 ∧ s.mem = k.mem ∧
      (∀ r ∈ regs, s.reg r = arg q r) ∧
      s.reg 7 = q.tag ∧ s.reg 6 = Placement.dataVA .a / 8 ∧ s.reg 2 = q.count ∧
      s.reg 1 = q.count := by
  dsimp only
  rw [ServicePilotXlateBridge.restoreL_eq (pages ok) (frame_tables l q small)]
  exact ready ok l q small

/-- Live translation of every frame slot is the identity (pilot-only). -/
theorem live_slots {b : ByteArray} (ok : check b = true) {x : XSt} (l : Loaded b x)
    (q : Request) (small : q.count ≤ 256) (r k : Nat) (hk : k < 22) :
    ServicePilotXlateBridge.liveTr b (build x q).m.mem r (frame false + 8*k) =
      some (frame false + 8*k) :=
  ServicePilotXlateBridge.xlate_lo (pages ok) (frame_tables l q small) .a r _
    (ServicePilotPopXlate.slot_lo k hk)

end FormLang.Architecture.ServicePilotOnly
