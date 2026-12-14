import FormLang.Architecture.ServicePilotOnlyBRestore
import FormLang.Architecture.ServicePilotCallerReady
import FormLang.Architecture.ServicePilotGuestIf
import FormLang.Architecture.ServicePilotEnterDepth

/-! Tenant B guest entry chain from checked image bytes (B mirror of the tenant A
chain `ServicePilotCallerReady` / `ServicePilotIretLink` / `ServicePilotGuestIf` /
`ServicePilotEnterDepth`).

Under `ServicePilotOnly.check b` (pure byte checks of the image: Enter, PublishB
call site 0x1310..0x1337, resume setup 0x1337..0x135c, restore 0x135c..0x1383,
page-table certificate) the chain is:

1. `enter_bytes`: the enter_guest slice is `ServicePilotEnter.bytes`, whose only
   potential writer of the saved-RSP word 0x117010 is the RSP store at depth
   `savedDepth` (`ServicePilotEnterDepth.enter_store`).
2. Publish (`ServicePilotPublishB.publish_path`): the call-site bytes decode to
   `pilotSite`; with `next` holding `token true` RAX becomes `token true` and
   control continues at the resume bytes 0x100337.
3. Resume + restore (`ServicePilotTenantB.pathT`, every immediate decoded from
   the image bytes): MOV CR3 loads B's job record word, IRETQ drops to CPL 3,
   and `Ready b .b` holds with `cr3 = jobCR3 b .b`.
4. GPRs: the 15 POPs restore each GPR from B's saved frame word
   (`OnlyBRestore.saved raw (slotOf g)`), equal to `argB q g` on `buildB`.
5. IF: the popped RFLAGS is 0x202 and CS is 0x23, so every user state with that
   CS/RFLAGS satisfies `ServicePilotAcceptStep.Inv` (CPL 3, IF = 1, IOPL = 0),
   and any guest run over the pinned user bytes (`ServicePilotGuestIf`) keeps
   it and takes the timer vector at the next boundary.

Main results: `entryB` (generic checked image, publish premises explicit),
`entryB_raw` (any loaded raw memory, no `buildB`), `entryB_pilot` (the real
embedded `pilot.elf`, publish TLB hit discharged by B's walk fill
`ServicePilotCallerReady.filledB_hits`).

Assumptions (all explicit premises):
* `LoadedX b x` / `LoadedB b raw`: table cells and B's record word come from the image;
* `q.count ≤ 256` (frame fixture `buildB`), or for `entryB_raw` CS slot RPL 3;
* publish: `Low.Hit z.m (8*result) false` and `z.m.mem (8*result) = token true`
  (for `entryB_pilot` the hit comes from `WalkableB m0` and `z.m = filledB m0`);
Gaps (not proved here): the frame slots of `buildB` are a fixture, not image
bytes (slot 17 = `entry q`, slot 19 = 0x202); IRETQ descriptor/canonical checks,
segment reset and TSS RSP0 semantics are not modeled; B's user code is assumed
to be the pinned 0x19000 segment mapped at 0x200000 under B's root (no page-table
proof here); `next = token true` is not derived from a pilot run. -/
namespace FormLang.Architecture.ServicePilotEntryB
open Backend.X64 X86 Sys.KBootPages BootCacheWalk ServicePilotFrame ServicePilotIretLink
  ServicePilotTenantB ServicePilotGprRestore ServicePilotOnlyB ServicePilotOnlyBRestore
open BootPair (token result)
open BootInterrupt (regs frame)
open ServicePilotAcceptStep (Inv execAll take ofPic)

/-- Enter bytes of a checked image and their unique saved-RSP writer. -/
theorem enter_bytes {b : ByteArray} (ok : ServicePilotOnly.check b = true) :
    b.extract 0x140f 0x1506 = ServicePilotEnter.bytes ∧
    ServicePilotEnterDepth.enterSw.zipIdx.filter
        (fun ((i, ins), _) => ServicePilotEnterDepth.mayWrite 0x10040f i ins) =
      [((0x2d, ServicePilotEnterDepth.storeIns), 12)] ∧
    ServicePilotEnterDepth.enterDepths.getD 12 none =
      some (some ServicePilotRetCheck.savedDepth) :=
  ⟨beq_iff_eq.mp (ServicePilotOnly.enter ok), ServicePilotEnterDepth.enter_store⟩

/-- IF/IOPL/CPL of the user state built from IRET's CS 0x23 and RFLAGS 0x202,
and preservation by any guest run over the pinned user bytes. -/
theorem guest_if (g : Sys.X86Trap.St) (cs : g.cs = 0x23) (f : g.rflags = 0x202) :
    Inv g ∧ ∀ (pcs : List Nat) (os : List ServicePilotAcceptStep.Op) (g' : Sys.X86Trap.St),
      pcs.mapM ServicePilotGuestIf.opAt = some os → execAll os g = some g' →
        Inv g' ∧ ∀ irr : Nat → Bool, irr 0 = true → take (ofPic irr g') = some 32 :=
  ⟨ServicePilotAcceptStep.inv_0x202 g cs f, fun pcs os g' hos e =>
    ⟨ServicePilotGuestIf.guest_bytes_if_stable pcs os hos g g'
      (ServicePilotAcceptStep.inv_0x202 g cs f) e,
     fun irr raised => ServicePilotGuestIf.guest_bytes_then_accept pcs os hos g g' cs f e irr raised⟩⟩

/-- Raw-memory form: any loaded memory with an RPL-3 CS slot. The path runs on the
RAX produced by the publish bytes; the IRET user state and restored GPRs are the
saved frame words. -/
theorem entryB_raw {b : ByteArray} (ok : ServicePilotOnly.check b = true) {raw : Nat → Nat}
    (l : LoadedB b raw) (cs : raw (frame true + 8*18) % 4 = 3) {z : XSt}
    (hit : Dispatch.Low.Hit z.m (8*result) false) (held : z.m.mem (8*result) = token true) :
    let k := ServicePilotReadyDerive.supervisor b raw .b
    BootCallSite.decode (b.extract 0x1310 0x1337) = some ServicePilotPublishB.pilotSite ∧
    (BootCallSite.reload ServicePilotPublishB.pilotSite z).r 0 = token true ∧
    BootCallSite.nextPC ServicePilotPublishB.pilotSite z = 0x100337 ∧
    ∃ s0 s u, pathT b ((BootCallSite.reload ServicePilotPublishB.pilotSite z).r 0) raw k =
        some (s0, u) ∧
      s = {s0 with reg := popAt raw (frame true) regs.reverse 0 s0.reg} ∧
      restorePathB b raw k = some (s, u) ∧
      Ready b .b s0 ∧ Ready b .b s ∧ s.cr3 = jobCR3 b .b ∧ s.cpl = 3 ∧ s.mem = k.mem ∧
      u = ⟨saved raw 17, saved raw 18, saved raw 19, saved raw 20, saved raw 21⟩ ∧
      (∀ g ∈ regs, s.reg g = saved raw (slotOf g)) := by
  intro k
  obtain ⟨dec, rax, n, eq⟩ :=
    ServicePilotPublishB.publish_path (ServicePilotOnly.publishB ok) hit held raw k
  have pages := ServicePilotOnly.pages ok
  obtain ⟨s0, u, h, rd0, -, -, -, hu⟩ := ServicePilotOnlyB.path_readyB ok raw k (saved raw)
    (l.2.trans (record_rootB b)) (fun _ _ _ => rfl) cs
    (ServicePilotReadyClose.supervisor_tables (byteTablesB l) .b)
    (ServicePilotReadyClose.supervisor_noGlobal _ .b)
  obtain ⟨s, u', h1, -, -, rd, c, lv, m, hu', sv⟩ := restored_raw ok l cs 0
  have hp : restorePathB b raw k =
      some ({s0 with reg := popAt raw (frame true) regs.reverse 0 s0.reg}, u) := by
    simp only [restorePathB, h, Option.map_some]
  rw [hp, Option.some.injEq, Prod.mk.injEq] at h1
  obtain ⟨hs, rfl⟩ := h1
  exact ⟨dec, rax, n, s0, s, u, eq.trans h, hs.symm, hp.trans (by rw [hs]), rd0, rd, c, lv, m,
    hu', sv⟩

/-- Tenant B entry over the frame fixture `buildB x q` of any checked image:
publish → resume → MOV CR3 (B's root) → POPs → IRETQ to CPL 3 with RFLAGS
0x202 (IF = 1, IOPL = 0), GPRs = `argB q`, and IF stays set under any guest run
of the pinned user bytes. -/
theorem entryB {b : ByteArray} (ok : ServicePilotOnly.check b = true) {x : XSt}
    (l : LoadedX b x) (q : Request) (small : q.count ≤ 256) {z : XSt}
    (hit : Dispatch.Low.Hit z.m (8*result) false) (held : z.m.mem (8*result) = token true) :
    let raw := (buildB x q).m.mem
    let k := ServicePilotReadyDerive.supervisor b raw .b
    b.extract 0x140f 0x1506 = ServicePilotEnter.bytes ∧
    BootCallSite.decode (b.extract 0x1310 0x1337) = some ServicePilotPublishB.pilotSite ∧
    (BootCallSite.reload ServicePilotPublishB.pilotSite z).r 0 = token true ∧
    BootCallSite.nextPC ServicePilotPublishB.pilotSite z = 0x100337 ∧
    ∃ s0 s u, pathT b ((BootCallSite.reload ServicePilotPublishB.pilotSite z).r 0) raw k =
        some (s0, u) ∧
      s = {s0 with reg := popAt raw (frame true) regs.reverse 0 s0.reg} ∧
      restorePathB b raw k = some (s, u) ∧
      Ready b .b s ∧ s.cr3 = jobCR3 b .b ∧ s.cpl = 3 ∧ s.mem = k.mem ∧
      u = ⟨entry q, 0x23, 0x202, 0x205000, 0x1b⟩ ∧
      (∀ g ∈ regs, s.reg g = saved raw (slotOf g)) ∧ (∀ g ∈ regs, s.reg g = argB q g) ∧
      (∀ g : Sys.X86Trap.St, g.cs = u.cs → g.rflags = u.rflags →
        Inv g ∧ ∀ (pcs : List Nat) (os : List ServicePilotAcceptStep.Op) (g' : Sys.X86Trap.St),
          pcs.mapM ServicePilotGuestIf.opAt = some os → execAll os g = some g' →
            Inv g' ∧ ∀ irr : Nat → Bool, irr 0 = true → take (ofPic irr g') = some 32) := by
  intro raw k
  have lb := loaded_buildB l q small
  obtain ⟨dec, rax, n, s0, s, u, hT, hs, hr, -, rd, c, lv, m, -, sv⟩ :=
    entryB_raw ok lb (by rw [buildB_slots x q 18 (by omega)]; simp [wordB, ServicePilotFrame.word])
      hit held
  obtain ⟨s', u', h1, -, -, -, -, -, -, hu, -, ga, -⟩ := ServicePilotOnlyBRestore.ready ok l q small 0
  rw [hr, Option.some.injEq, Prod.mk.injEq] at h1
  obtain ⟨rfl, rfl⟩ := h1
  refine ⟨(enter_bytes ok).1, dec, rax, n, s0, s, u, hT, hs, hr, rd, c, lv, m, hu, sv, ga, ?_⟩
  intro g gc gf
  rw [hu] at gc gf
  exact guest_if g gc gf

/-- The real embedded `pilot.elf`: no image premise, and the publish TLB hit on
`next` comes from B's walk fills under B's loaded root (`WalkableB`). -/
theorem entryB_pilot {x : XSt} (l : LoadedX ServicePilotWitnessElf.pilot x) (q : Request)
    (small : q.count ≤ 256) {z : XSt} {m0 : X86.MSt} (w : ServicePilotCallerReady.WalkableB m0)
    (hz : z.m = ServicePilotCallerReady.filledB m0) (held : z.m.mem (8*result) = token true) :
    let b := ServicePilotWitnessElf.pilot
    let raw := (buildB x q).m.mem
    let k := ServicePilotReadyDerive.supervisor b raw .b
    (BootCallSite.reload ServicePilotPublishB.pilotSite z).r 0 = token true ∧
    BootCallSite.nextPC ServicePilotPublishB.pilotSite z = 0x100337 ∧
    ∃ s0 s u, pathT b ((BootCallSite.reload ServicePilotPublishB.pilotSite z).r 0) raw k =
        some (s0, u) ∧
      restorePathB b raw k = some (s, u) ∧
      Ready b .b s ∧ s.cr3 = jobCR3 b .b ∧ s.cpl = 3 ∧
      u = ⟨entry q, 0x23, 0x202, 0x205000, 0x1b⟩ ∧ (∀ g ∈ regs, s.reg g = argB q g) := by
  intro b raw k
  have hit : Dispatch.Low.Hit z.m (8*result) false := by
    rw [hz]; exact (ServicePilotCallerReady.filledB_hits w).dest false
  obtain ⟨-, -, rax, n, s0, s, u, hT, -, hr, rd, c, lv, -, hu, -, ga, -⟩ :=
    entryB ServicePilotWitnessElf.pilot_check l q small hit held
  exact ⟨rax, n, s0, s, u, hT, hr, rd, c, lv, hu, ga⟩

#print axioms entryB
#print axioms entryB_raw
#print axioms entryB_pilot

end FormLang.Architecture.ServicePilotEntryB
