import FormLang.Architecture.ServicePilotTenantBPublish

/-! The pilot's tenant-generic publish site, pinned from the linked pilot ELF.

`ServicePilotEnter.publish` pins the enter_guest tail `MOV EAX, jobA; JMP resume`
(0x1004fc), which only ever publishes `token false`. Tenant B reaches `resume`
(0x100337) through the other predecessor: the dispatch call site
0x100310..0x100337 that ends in

    0x100326  48 8b 04 25 30 11 10 00   MOV RAX, [0x101130]   (next)
    0x10032e  48 85 c0                  TEST RAX, RAX
    0x100331  0f 84 f2 02 00 00         JZ done (0x100629)
    0x100337  resume:                   (fall through)

* `pilotCall`, `check`: the 39 bytes at file offset 0x1310 (VA 0x100310), read
  from the linked pilot ELF (`kernel` and `pilot.elf` of
  `scripts/check-mailbox-boot.sh` agree; `nm`: dispatch 0x1002fd,
  resume 0x100337, form_dispatch 0x100670, done 0x100629).
* `decoded`: `BootCallSite.decode` (the existing byte decoder of this slice)
  maps them to `pilotSite`: reload address `8*result` = 0x101130,
  fall-through `resumePC` 0x100337 = first byte of `resumeAt`
  (`resume_offset`), `donePC` 0x100629.
* `publish`: for every state with a translated reload, the bytes put
  `mem 0x101130` (whatever value, hence whichever token) in RAX and continue at
  0x100337 iff it is nonzero. Nothing in the bytes depends on the tenant.
* `publish_path`: if `next` holds `token t`, the RAX consumed at `resume` is
  `token t`, so `pathT b RAX = pathT b (token t)`; for `t = true` that is
  `pathB` (`publish_pathB`), for `t = false` the A path.
* `same_publish`: the paired reference site (`BootCallSite.service`) has the same
  reload address and resume target, so `reload service = reload pilotSite`
  definitionally on every state (`reload_eq`). Hence the run's
  `p.a.out = reload service p.a.z` *is* the pilot bytes' RAX:
  `run_publish` gives RAX = `token true` and next PC 0x100337 from the loaded run,
  and `ready_published` restates `ServicePilotTenantBPublish.ready_entry` with
  RAX taken from the pilot publish bytes.

Remaining premises / gaps:
1. The pilot and paired images differ at this slice (CALL rel32 to
   form_dispatch 0x100670 vs 0x100640, JZ rel32 to 0x100629 vs 0x101044), so
   `PairedImage.accept b = true → ¬ check b` (`paired_excludes`). Theorems that
   need both `ServiceCapstone.check b` and the pilot `check b` are vacuous;
   `ready_published` therefore does *not* assume `check b`. It uses only the
   tenant-independent facts shared by both sites (reload address and resume
   PC, `same_publish`), which hold for the paired `service` already used by
   the run. The pre-existing combination `ServiceCapstone.check` +
   `ServicePilotEnter.check` in `ready_entry` has the same pilot/paired
   tension at other offsets (not resolved here).
2. Instruction semantics are those of `BootCallSite.reload`/`nextPC`
   (`X86.step` LD via TLB `Hit`, TEST, ZF branch); no decode of the CALL target
   body. Control flow from `resume` onward is `pathT` (`ServicePilotTenantB`).
3. Fetch, interrupts between `MOV` and `resume`, and the CPL0 TLB `Hit` on
   0x101130 are premises (as in `BootCallSite`). -/
namespace FormLang.Architecture.ServicePilotPublishB
open Backend.X64 Backend.X64.Dispatch BootPair BootCallSite X86 ServicePilotTenantB ServicePilotIretLink
  ServicePilotTlb Sys.KBootPages
open BootInterrupt (frame)

/-- Linked pilot ELF bytes, file offset 0x1310..0x1337 (VA 0x100310). -/
def pilotCall : ByteArray := ⟨#[
  0xb9,0x30,0x11,0x10,0x00, 0x48,0xc1,0xef,0x03, 0x48,0xc1,0xee,0x03, 0x48,0xc1,0xe9,0x03,
  0xe8,0x4a,0x03,0x00,0x00, 0x48,0x8b,0x04,0x25,0x30,0x11,0x10,0x00,
  0x48,0x85,0xc0, 0x0f,0x84,0xf2,0x02,0x00,0x00]⟩

def check (b : ByteArray) := b.extract 0x1310 0x1337 == pilotCall

/-- The decoded pilot call site. -/
def pilotSite : Site := ⟨8*result,0x100670,0x100326,8*result,0x100337,0x100629⟩

theorem decoded {b : ByteArray} (ok : check b) :
    BootCallSite.decode (b.extract 0x1310 0x1337) = some pilotSite := by
  rw [show b.extract 0x1310 0x1337 = pilotCall from beq_iff_eq.mp ok]
  decide +kernel

/-- The publish bytes themselves, as an instruction listing. -/
theorem publish_bytes {b : ByteArray} (ok : check b) :
    (b.extract 0x1326 0x1337).data.toList =
      [0x48,0x8b,0x04,0x25,0x30,0x11,0x10,0x00, 0x48,0x85,0xc0, 0x0f,0x84,0xf2,0x02,0x00,0x00] := by
  have h : b.extract 0x1310 0x1337 = pilotCall := beq_iff_eq.mp ok
  have e : b.extract 0x1326 0x1337 = (b.extract 0x1310 0x1337).extract 22 39 := by
    rw [ByteArray.extract_extract]; rfl
  rw [e, h]; decide +kernel

/-- The fall-through target is the first byte of `resumeAt` (file offset 0x1337). -/
theorem resume_offset : pilotSite.resumePC - 0x100000 + 0x1000 = 0x1337 := by decide

theorem same_publish : pilotSite.reload = service.reload ∧ pilotSite.resumePC = service.resumePC ∧
    pilotSite.reload = 0x101130 := by decide

/-- `reload` depends only on the reload address. -/
theorem reload_eq (z : XSt) : reload pilotSite z = reload service z := rfl

theorem paired_excludes {b : ByteArray} (cert : PairedImage.accept b = true) : ¬ check b := by
  intro ok
  have h := (BootCallSite.linked cert).1
  rw [decoded ok] at h
  exact absurd (Option.some.inj h) (by decide)

/-- The publish semantics: RAX := [0x101130] (any value), continue at
`resume` iff nonzero. Tenant-independent. -/
theorem publish {c : Site} {z : XSt} (hit : Low.Hit z.m c.reload false) :
    (reload c z).r 0 = z.m.mem c.reload ∧
    nextPC c z = if z.m.mem c.reload = 0 then c.donePC else c.resumePC := by
  let a := (exec1 .ret z).set 0 c.reload
  have eq : a.m.reg 0 = c.reload := rfl
  have tr := Low.translate (m := a.m) (a := c.reload) (w := false) hit
  have read : (exec1 (.ld 0 0) a).r 0 = z.m.mem c.reload := by
    simp only [exec1,x86,X86.step,eq,tr]; rfl
  refine ⟨read,?_⟩
  change (if decide ((exec1 (.ld 0 0) a).r 0 = 0) then c.donePC else c.resumePC) = _
  simp only [read,decide_eq_true_eq]

private theorem token_ne (t : Bool) : token t ≠ 0 := by cases t <;> decide

/-- Whichever token `next` holds is the RAX consumed by `resume`, and `pathT`
runs on it. -/
theorem publish_path {b : ByteArray} (ok : check b) {z : XSt} {t : Bool}
    (hit : Low.Hit z.m (8*result) false) (held : z.m.mem (8*result) = token t)
    (raw : Nat → Nat) (k : MSt) :
    BootCallSite.decode (b.extract 0x1310 0x1337) = some pilotSite ∧
    (reload pilotSite z).r 0 = token t ∧ nextPC pilotSite z = 0x100337 ∧
    pathT b ((reload pilotSite z).r 0) raw k = pathT b (token t) raw k := by
  obtain ⟨r, n⟩ := publish (c := pilotSite) hit
  have r' : (reload pilotSite z).r 0 = token t := r.trans held
  refine ⟨decoded ok, r', ?_, by rw [r']⟩
  rw [n]; change (if z.m.mem (8*result) = 0 then _ else _) = _
  rw [held]; simp only [token_ne t, ite_false]; rfl

theorem publish_pathB {b : ByteArray} (ok : check b) {z : XSt}
    (hit : Low.Hit z.m (8*result) false) (held : z.m.mem (8*result) = token true)
    (raw : Nat → Nat) (k : MSt) :
    pathT b ((reload pilotSite z).r 0) raw k = pathB b raw k :=
  (publish_path ok hit held raw k).2.2.2

open Guest ServiceRun ServiceCertificate

variable {b : Image} {uart : Receipt.Bytes} {B : Nat} {lsr : Nat → Nat}

/-- From the loaded run: the publish semantics shared by the pilot bytes
(`pilotSite`) and the paired site put `token true` in RAX and fall through to
`resume`. -/
theorem run_publish (ok : ServiceCapstone.check b = some uart) (exit : Exit.check b)
    {p : Pair b B lsr} {scratch : Sys.X86Trap.St} {gf : Nat → Nat}
    {retire : BootInterrupt.Hook} (run : ServiceLoaded.Result p uart scratch gf retire) :
    (reload pilotSite p.a.z).r 0 = token true ∧ nextPC pilotSite p.a.z = 0x100337 := by
  have n := (outcome ok exit p).next
  refine ⟨run.post.selected, ?_⟩
  unfold nextPC at n ⊢
  rw [reload_eq]
  cases h : (reload service p.a.z).zf <;> simp only [h] at n ⊢
  · rfl
  · exact absurd n (by decide)

/-- `ServicePilotTenantBPublish.ready_entry` with RAX read by the publish
semantics of the pilot bytes. -/
theorem ready_published (ok : ServiceCapstone.check b = some uart) (exit : Exit.check b)
    (enter : ServicePilotEnter.check b)
    {p : Pair b B lsr} {scratch : Sys.X86Trap.St} {gf : Nat → Nat}
    {retire : BootInterrupt.Hook} (run : ServiceLoaded.Result p uart scratch gf retire) (r : Nat) :
    let raw := p.a.out.m.mem
    let k := ServicePilotReadyDerive.supervisor b raw .b
    let w := fun i => raw (frame true + 8*i)
    nextPC pilotSite p.a.z = pilotSite.resumePC ∧
    ∃ s u, pathT b ((reload pilotSite p.a.z).r 0) raw k = some (s, u) ∧
      BootCacheWalk.Ready b .b s ∧ s.cr3 = jobCR3 b .b ∧ s.cpl = 3 ∧
      u = ⟨w 17, w 18, w 19, w 20, w 21⟩ ∧ u.1 = 0x200002 ∧ u.2 % 4 = 3 := by
  intro raw k w
  obtain ⟨s, u, h, -, -, -, -, rd, c, l, -, hu, f17, f18⟩ :=
    ServicePilotTenantBPublish.ready_entry ok enter run r
  exact ⟨(run_publish ok exit run).2, s, u, h, rd, c, l, hu, f17, f18⟩

end FormLang.Architecture.ServicePilotPublishB
