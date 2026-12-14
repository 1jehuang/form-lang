import FormLang.Architecture.ServicePilotSlot17
import FormLang.Architecture.ServicePilotWitnessElf

/-! Tenant B on the real pilot ELF with the loader premise discharged by a run
of an ELF32 PT_LOAD loader, without `ServiceCapstone.check`.

`ServiceLoader.load` is only specified for the Receipt layout (`Receipt.accept`),
which the pilot does not satisfy (its program headers differ: text 0x963 bytes,
data filesz 0x16000 / memsz 0x1b600, rodata at 0x11d000). So this file defines
a header-driven loader:
* `segments b`: the PT_LOAD entries decoded from `e_phoff` (offset 28) and
  `e_phnum` (offset 44), each `(p_offset, p_paddr, p_filesz, p_memsz)`;
* `load b ram`: physical byte writes of every segment in order over arbitrary
  RAM, bytes past `p_filesz` zeroed (BSS).

Results:
* `pilot_segments`: the decoded header table of the real `pilot` (kernel).
* `cold`: for any image with the pilot layout, every 8-byte word inside the
  file-backed part of the data segment (0x101000..0x117000) of the loadedSt RAM
  equals `byteImageMem b`. `loadedRawB`/`loadedX`: hence `LoadedB`/`LoadedX` hold
  for the loadedSt memory, for any initial RAM and any other state fields.
* `ready_any`, `ready_staged`, `published_staged`, `ready_token`: the
  `ServicePilotSlot17`/`ServicePilotOnlyBRestore` tenant-B theorems on the real
  `pilot`, with `pilot_check` and the loader run substituted for both
  `ServicePilotOnly.check` and `LoadedX`.
* `next_cold`, `publish_cold`: RAX cannot come from the image. The pilot's
  `next` word (0x101130, read by the publish site) is 0 in the loadedSt image, so
  on loadedSt memory the publish bytes give RAX = 0 and branch to `done`.
  `RAX = token true` therefore needs the dispatcher's runtime store to `next`.

Remaining premises: `q.count ≤ 256`, `Resume q` (slot 17), and RAX = `token
true` (equivalently a translated `next` holding `token true` after the
dispatcher's store, as in `published_staged`). That `pilot` equals the
deployed file is the generator copy plus SHA-256 (`ServicePilotWitnessElf`). -/
namespace FormLang.Architecture.ServicePilotLoadedRun
open Backend.X64 X86 BootCacheWalk ServicePilotTlb
  ServicePilotFrame ServicePilotIretLink ServicePilotTableBridge ServicePilotGprRestore
  ServicePilotTenantB
open Sys.KBootPages (jobCR3)
open BootByteWalk (Bytes readLE word)
open BootPair (token)
open BootInterrupt (regs frame)
open ServicePilotOnlyB (LoadedB)
open ServicePilotOnlyBRestore (LoadedX)
open ServicePilotSlot17 (Resume)
open ServicePilotWitnessElf (pilot pilot_check pilotView)

local notation "rd" => Sys.KBootPages.le

/-! ## Header-driven PT_LOAD loader -/

structure Segment where
  off : Nat
  pa : Nat
  filesz : Nat
  memsz : Nat
  deriving DecidableEq

/-- Program header `i` at `phoff`, if it is PT_LOAD. -/
def decode (b : ByteArray) (phoff i : Nat) : Option Segment :=
  let p := phoff + 32*i
  if rd b p 4 = 1 then
    some ⟨rd b (p+4) 4, rd b (p+12) 4, rd b (p+16) 4, rd b (p+20) 4⟩
  else none

def segments (b : ByteArray) : List Segment :=
  (List.range (rd b 44 2)).filterMap (decode b (rd b 28 4))

def put (m : Bytes) (p : Nat) (v : UInt8) : Bytes := fun a => if a = p then v else m a

def copy (m : Bytes) (pa : Nat) (src : Bytes) : Nat → Bytes
  | 0 => m
  | n+1 => put (copy m pa src n) (pa+n) (src n)

def install (b : ByteArray) (m : Bytes) (s : Segment) : Bytes :=
  copy m s.pa (fun j => if j < s.filesz then b[s.off+j]?.getD 0 else 0) s.memsz

/-- Physical PT_LOAD writes in header order over arbitrary RAM. -/
def load (b : ByteArray) (ram : Bytes) : Bytes := (segments b).foldl (install b) ram

theorem copied (m : Bytes) (pa : Nat) (src : Bytes) (n a : Nat) :
    copy m pa src n a = if pa ≤ a ∧ a < pa+n then src (a-pa) else m a := by
  induction n with
  | zero => rw [copy, ite_eq_right (by omega)]
  | succ n ih =>
    rw [copy, put, ih]
    by_cases eq : a = pa+n
    · subst a; simp
    · simp only [ite_eq_right eq, show (pa ≤ a ∧ a < pa+(n+1)) ↔ (pa ≤ a ∧ a < pa+n) by omega]

theorem installed (b : ByteArray) (m : Bytes) (s : Segment) (a : Nat) :
    install b m s a =
      if s.pa ≤ a ∧ a < s.pa+s.memsz then
        (if a - s.pa < s.filesz then b[s.off+(a-s.pa)]?.getD 0 else 0)
      else m a := by
  simp only [install, copied]

/-! ## The real pilot's program headers -/

/-- The pilot layout: text, data (+BSS), rodata, guest. -/
def layout : List Segment :=
  [⟨0x1000, 0x100000, 0x963, 0x963⟩, ⟨0x2000, 0x101000, 0x16000, 0x1b600⟩,
   ⟨0x18000, 0x11d000, 0xdbf, 0xdbf⟩, ⟨0x19000, 0x200000, 0x1a2, 0x1a2⟩]

theorem pilot_segments : segments pilot = layout := by
  delta segments decode
  simp only [pilotView.le]
  decide +kernel

/-- Inside the file-backed data range the loadedSt byte is the image byte. -/
theorem data_byte {b : ByteArray} (h : segments b = layout) (ram : Bytes) (a : Nat)
    (lo : 0x101000 ≤ a) (hi : a < 0x117000) :
    load b ram a = b[0x2000 + (a - 0x101000)]?.getD 0 := by
  simp only [load, h, layout, List.foldl_cons, List.foldl_nil, installed]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
    ite_eq_left (by omega)]

/-- Word agreement with the cold image oracle on the file-backed data range. -/
theorem cold {b : ByteArray} (h : segments b = layout) (ram : Bytes) (a : Nat)
    (lo : 0x101000 ≤ a) (hi : a + 8 ≤ 0x117000) :
    word (load b ram) a = byteImageMem b a := by
  suffices ∀ n a, 0x101000 ≤ a → a+n ≤ 0x117000 →
      readLE (load b ram) a n = rd b (8192+(a-0x101000)) n from this 8 a lo hi
  intro n
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro p hp hn
    rw [readLE, Sys.KBootPages.le, ih _ (by omega) (by omega), data_byte h ram p hp (by omega),
      show 8192+(p+1-0x101000) = 8192+(p-0x101000)+1 by omega]

theorem loadedRawB {b : ByteArray} (h : segments b = layout) (ram : Bytes) :
    LoadedB b (word (load b ram)) := by
  refine ⟨fun a c => ?_, ?_⟩
  · have := ServicePilotTableRun.cell_range c
    exact cold h ram a (by omega) (by omega)
  · exact cold h ram _ (by decide) (by decide)

/-- Any machine state whose memory is the loadedSt RAM. -/
def loadedSt (b : ByteArray) (x : XSt) (ram : Bytes) : XSt :=
  {x with m := {x.m with mem := word (load b ram)}}

theorem loadedX {b : ByteArray} (h : segments b = layout) (x : XSt) (ram : Bytes) :
    LoadedX b (loadedSt b x ram) := loadedRawB h ram

theorem pilot_loadedX (x : XSt) (ram : Bytes) : LoadedX pilot (loadedSt pilot x ram) :=
  loadedX pilot_segments x ram

/-! ## Tenant B on the real pilot, loader premise discharged -/

/-- Every request: B is `Ready` from the loadedSt pilot with IRET RIP `entry q`
and all 15 GPRs equal to `argB q`. -/
theorem ready_any (x : XSt) (ram : Bytes) (q : Request) (small : q.count ≤ 256) (r : Nat) :
    let raw := (buildB (loadedSt pilot x ram) q).m.mem
    let k := ServicePilotReadyDerive.supervisor pilot raw .b
    ∃ s u, restorePathB pilot raw k = some (s, u) ∧ Ready pilot .b s ∧
      s.cr3 = jobCR3 pilot .b ∧ s.cpl = 3 ∧ u.1 = entry q ∧ (u.1 = 0x200002 ↔ Resume q) ∧
      (∀ g ∈ regs, s.reg g = argB q g) :=
  ServicePilotSlot17.ready_staged_any pilot_check (pilot_loadedX x ram) q small r

/-- `ServicePilotSlot17.ready_staged` on the loadedSt pilot. -/
theorem ready_staged (x : XSt) (ram : Bytes) (q : Request) (small : q.count ≤ 256)
    (res : Resume q) {rax : Nat} (sel : rax = token true) (r : Nat) :
    let raw := (buildB (loadedSt pilot x ram) q).m.mem
    let k := ServicePilotReadyDerive.supervisor pilot raw .b
    let w := fun i => raw (frame true + 8*i)
    ∃ s u, pathT pilot rax raw k = some (s, u) ∧ pathB pilot raw k = some (s, u) ∧
      restorePathB pilot raw k =
        some ({s with reg := popAt raw (frame true) regs.reverse 0 s.reg}, u) ∧
      restoreXB pilot raw k = restorePathB pilot raw k ∧
      restoreLB pilot raw r k = restorePathB pilot raw k ∧
      Ready pilot .b s ∧ s.cr3 = jobCR3 pilot .b ∧ s.cpl = 3 ∧ s.mem = k.mem ∧
      u = ⟨w 17, w 18, w 19, w 20, w 21⟩ ∧ u.1 = 0x200002 ∧ u.2 % 4 = 3 ∧
      (∀ g ∈ regs, popAt raw (frame true) regs.reverse 0 s.reg g = argB q g) :=
  ServicePilotSlot17.ready_staged pilot_check (pilot_loadedX x ram) q small res sel r

/-- `ServicePilotOnlyBRestore.ready_token` on the loadedSt pilot. -/
theorem ready_token (x : XSt) (ram : Bytes) (q : Request) (small : q.count ≤ 256)
    {rax : Nat} (sel : rax = token true) :
    let raw := (buildB (loadedSt pilot x ram) q).m.mem
    let k := ServicePilotReadyDerive.supervisor pilot raw .b
    ∃ s u, pathT pilot rax raw k = some (s, u) ∧ Ready pilot .b s ∧
      s.cr3 = jobCR3 pilot .b ∧ s.cpl = 3 ∧
      (restorePathB pilot raw k).map (fun su => ∀ g ∈ regs, su.1.reg g = argB q g) = some True :=
  ServicePilotOnlyBRestore.ready_token pilot_check (pilot_loadedX x ram) q small sel

/-- RAX read by the pilot publish bytes from `z`: B ready on the loadedSt pilot. -/
theorem published_staged {z : XSt}
    (hit : Dispatch.Low.Hit z.m (8*BootPair.result) false)
    (held : z.m.mem (8*BootPair.result) = token true)
    (x : XSt) (ram : Bytes) (q : Request) (small : q.count ≤ 256) (res : Resume q) :
    let raw := (buildB (loadedSt pilot x ram) q).m.mem
    let k := ServicePilotReadyDerive.supervisor pilot raw .b
    let w := fun i => raw (frame true + 8*i)
    BootCallSite.nextPC ServicePilotPublishB.pilotSite z =
      ServicePilotPublishB.pilotSite.resumePC ∧
    ∃ s u, pathT pilot ((BootCallSite.reload ServicePilotPublishB.pilotSite z).r 0) raw k =
        some (s, u) ∧
      Ready pilot .b s ∧ s.cr3 = jobCR3 pilot .b ∧ s.cpl = 3 ∧
      u = ⟨w 17, w 18, w 19, w 20, w 21⟩ ∧ u.1 = 0x200002 ∧ u.2 % 4 = 3 :=
  ServicePilotSlot17.published_staged pilot_check hit held (pilot_loadedX x ram) q small res

/-! ## RAX is not an image fact -/

/-- The pilot's `next` word is 0 in the loadedSt image (it lives in .data). -/
theorem next_cold (ram : Bytes) : word (load pilot ram) (8*BootPair.result) = 0 := by
  rw [cold pilot_segments ram _ (by decide) (by decide)]
  simp only [byteImageMem, pilotView.le]
  decide +kernel

/-- On freshly loadedSt memory the publish bytes read RAX = 0 and branch to
`done`: `RAX = token true` needs the dispatcher's runtime store to `next`. -/
theorem publish_cold (x : XSt) (ram : Bytes)
    (hit : Dispatch.Low.Hit (loadedSt pilot x ram).m (8*BootPair.result) false) :
    (BootCallSite.reload ServicePilotPublishB.pilotSite (loadedSt pilot x ram)).r 0 = 0 ∧
    BootCallSite.nextPC ServicePilotPublishB.pilotSite (loadedSt pilot x ram) =
      ServicePilotPublishB.pilotSite.donePC := by
  obtain ⟨r, n⟩ := ServicePilotPublishB.publish (c := ServicePilotPublishB.pilotSite) hit
  have z : (loadedSt pilot x ram).m.mem ServicePilotPublishB.pilotSite.reload = 0 := next_cold ram
  exact ⟨r.trans z, by rw [n, z]; rfl⟩

end FormLang.Architecture.ServicePilotLoadedRun
