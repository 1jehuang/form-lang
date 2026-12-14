import FormLang.Architecture.ServicePilotGprRestore
import FormLang.Architecture.ServiceSupervisor

/-! The POP slots of `ServicePilotGprRestore` under the job translation.

`ServicePilotGprRestore.restorePath` reads the 15 POP slots (and the IRET
slots above them) from raw physical memory at `frame false + 8*k`. After
`MOV CR3, jobCR3 b .a` those reads are virtual. Here:

* `phys b t v`: the supervisor-mode physical address of `v` by the
  `ServiceSupervisor.walk` page walk from `jobCR3 b t` over the image bytes,
  `none` on a fault or a permission failure for a CPL-0 read.
* `slot_ident`: for every slot `k < 22` (15 POPs, the two ADD RSP words and
  the five IRET words) and both roots, `phys` is the identity, the leaf is
  supervisor-only (`u = false`), writable, and `X86.allowed` for any CPL-0
  read.
* `popX`: POPs reading `raw` at the translated address; `popX_eq` equals it
  to `popAt` (raw reads equal translated reads), and `restoreX_eq` makes
  `restoreX` (translated POPs) equal `restorePath`.
* `ready`: `ServicePilotGprRestore.ready` restated with the registers given by
  the translated reads.

Undischarged premise (model boundary, named): `phys` is the fresh byte walk
of `ServiceSupervisor.walk` over `ServiceSupervisor.image b`, not
`X86.xlate` on the live `MSt` (its TLB contents and live table words). The
link from `X86.xlate (supervisor ...)` to this walk is not proved here. -/
namespace FormLang.Architecture.ServicePilotPopXlate
open Backend.X64 Guest BootPair ServiceRun ServiceCertificate ServiceHandoff ServiceReuse
open X86 Sys.KBootPages BootCacheLive BootCacheWalk ServicePilotTlb ServicePilotFrame
  ServicePilotIretLink ServicePilotTlbReuse ServicePilotTableBridge ServicePilotGprRestore
open BootInterrupt (regs frame)

/-- Physical address of `v` from a walk result, rejecting user leaves. -/
def leafPhys (r : Option X86.Leaf) (v : Nat) : Option Nat :=
  match r with
  | some L => if L.u = false then some (L.frame + v % 4096) else none
  | none => none

/-- Supervisor-mode (CPL 0) read translation from `jobCR3 b t`. -/
def phys (b : ByteArray) (t : Sys.KBootPages.Tenant) (v : Nat) : Option Nat :=
  leafPhys (BootByteWalk.walkBytes v 3 (jobCR3 b t) true true false
    (ServiceSupervisor.image b)).1 v

/-- Slot addresses are all below 2 MiB. -/
theorem slot_lo (k : Nat) (hk : k < 22) : frame false + 8*k < 2^21 := by
  have : frame false = 0x10cf50 := rfl
  omega

/-- `phys` from a walk equation with a supervisor-only leaf. -/
theorem phys_of {b : ByteArray} {t : Sys.KBootPages.Tenant} {v : Nat} {L : X86.Leaf} {n : Nat} {m : BootByteWalk.Bytes}
    (h : BootByteWalk.walkBytes v 3 (jobCR3 b t) true true false (ServiceSupervisor.image b) =
      (some L, n, m)) (hu : L.u = false) : phys b t v = some (L.frame + v % 4096) := by
  unfold phys; rw [h]; simp [leafPhys, hu]

/-- Below 2 MiB, the supervisor translation from either job root is the
identity, through a supervisor-only writable leaf allowing any CPL-0 read. -/
theorem ident {b : ByteArray} (pages : Sys.KBootPages.accept b) (t : Sys.KBootPages.Tenant)
    (v : Nat) (lo : v < 2^21) :
    phys b t v = some v ∧
    ∃ L m, BootByteWalk.walkBytes v 3 (jobCR3 b t) true true false
        (ServiceSupervisor.image b) = (some L,3,m) ∧
      L.frame + v % 4096 = v ∧ L.u = false ∧ L.w = true ∧
      ∀ s : MSt, s.cpl ≠ 3 → allowed s false L.w L.u L.pk = true := by
  have w := ServiceSupervisor.walk pages t v lo
  have id : v/4096*4096 + v % 4096 = v := by omega
  refine ⟨?_, _, _, w, id, rfl, rfl, fun s c => ?_⟩
  · exact (phys_of w rfl).trans (congrArg some id)
  · simp [allowed, c]

/-- The 22 frame slots (15 POPs, two ADD RSP words, five IRET words) under
both job roots. -/
theorem slot_ident {b : ByteArray} (pages : Sys.KBootPages.accept b) (t : Sys.KBootPages.Tenant)
    (k : Nat) (hk : k < 22) :
    phys b t (frame false + 8*k) = some (frame false + 8*k) ∧
    ∃ L m, BootByteWalk.walkBytes (frame false + 8*k) 3 (jobCR3 b t) true true false
        (ServiceSupervisor.image b) = (some L,3,m) ∧
      L.frame + (frame false + 8*k) % 4096 = frame false + 8*k ∧ L.u = false ∧ L.w = true ∧
      ∀ s : MSt, s.cpl ≠ 3 → allowed s false L.w L.u L.pk = true :=
  ident pages t _ (slot_lo k hk)

/-- Page-table acceptance from the capstone check. -/
theorem pages_of {b : Image} {uart : Receipt.Bytes} (ok : ServiceCapstone.check b = some uart) :
    Sys.KBootPages.accept b := by
  obtain ⟨p,_⟩ := ServiceCertificate.gate
    (ServicePolicy.admission_iff.mp (ServiceCapstone.accepted ok).1).1
  exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp p).1).1

/-- POPs reading `raw` at the `phys` translation of each slot. -/
def popX (raw : Nat → Nat) (tr : Nat → Option Nat) (sp : Nat) :
    List Nat → Nat → (Nat → Nat) → Nat → Nat
  | [], _, f => f
  | r :: rs, k, f => popX raw tr sp rs (k+1) (upd f r (raw ((tr (sp + 8*k)).getD 0)))

/-- Translated reads equal raw reads on the slots. -/
theorem popX_eq (raw : Nat → Nat) (tr : Nat → Option Nat) (sp n : Nat)
    (h : ∀ k, k < n → tr (sp + 8*k) = some (sp + 8*k)) :
    ∀ (l : List Nat) (k : Nat) (f : Nat → Nat), k + l.length ≤ n →
      popX raw tr sp l k f = popAt raw sp l k f
  | [], _, _, _ => rfl
  | r :: rs, k, f, hl => by
    simp only [popX, popAt, h k (by simp at hl; omega), Option.getD_some]
    exact popX_eq raw tr sp n h rs (k+1) _ (by simp at hl; omega)

/-- Under the `jobCR3 b .a` translation, the 15 POPs read the same words as the
raw reads of `restorePath`. -/
theorem pops_xlate {b : ByteArray} (pages : Sys.KBootPages.accept b) (raw : Nat → Nat)
    (f : Nat → Nat) :
    popX raw (phys b .a) (frame false) regs.reverse 0 f = popAt raw (frame false) regs.reverse 0 f :=
  popX_eq raw _ _ 22 (fun k hk => (slot_ident pages .a k hk).1) _ _ _ (by decide)

/-- `restorePath` with the POPs read through `phys b .a`. -/
def restoreX (b : ByteArray) (raw : Nat → Nat) (k : MSt) : Option (MSt × User) :=
  (supervisorPath b raw k).map fun su =>
    ({su.1 with reg := popX raw (phys b .a) (frame false) regs.reverse 0 su.1.reg}, su.2)

/-- The translated and raw restore paths coincide. -/
theorem restoreX_eq {b : ByteArray} (pages : Sys.KBootPages.accept b) (raw : Nat → Nat)
    (k : MSt) : restoreX b raw k = restorePath b raw k := by
  simp only [restoreX, restorePath, pops_xlate pages]

variable {b : Image} {uart : Receipt.Bytes} {B : Nat} {lsr : Nat → Nat}

/-- `ServicePilotGprRestore.ready` with the registers given by POP reads
translated under `jobCR3 b .a`. -/
theorem ready (ok : ServiceCapstone.check b = some uart)
    (enter : ServicePilotEnter.check b)
    {p : Pair b B lsr} {scratch : Sys.X86Trap.St} {gf : Nat → Nat}
    {retire : BootInterrupt.Hook} (run : ServiceLoaded.Result p uart scratch gf retire)
    (q : Request) (small : q.count ≤ 256) :
    let k := ServicePilotReadyDerive.supervisor b (build p.d.out q).m.mem .a
    ∃ s u, restoreX b (build p.d.out q).m.mem k = some (s, u) ∧ Ready b .a s ∧
      s.cr3 = jobCR3 b .a ∧ s.cpl = 3 ∧ s.mem = k.mem ∧
      (∀ r ∈ regs, s.reg r = arg q r) ∧
      s.reg 7 = q.tag ∧ s.reg 6 = Placement.dataVA .a / 8 ∧ s.reg 2 = q.count ∧
      s.reg 1 = q.count := by
  dsimp only
  rw [restoreX_eq (pages_of ok)]
  exact ServicePilotGprRestore.ready ok enter run q small

end FormLang.Architecture.ServicePilotPopXlate
