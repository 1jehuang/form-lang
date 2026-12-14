import FormLang.Architecture.ServicePilotTenantB

/-! Discharging the two tenant B premises of `ServicePilotTenantB` from the
loaded pilot's own execution.

Premise 1 (RAX = `token true`). The pilot's real dispatch is lane A's terminal
dispatch wrapper (`ServiceRun.Lane`, branch `ServiceDispatch.Branch`) that ends
the first lane of `ServiceLoaded.Result`. Its output `p.a.out` carries
`p.a.out.r 0 = token true` (`ServiceOutcome.Outcome.selected`, part of the run).
So `pathT b (p.a.out.r 0) = pathB b` (`select_b`): the B path is the path
parameterized by the *dispatched* RAX, not an assumed constant.

Premise 2 (B's frame). B's real entry memory is `M := p.a.out.m.mem`: the
loaded run restores B from `BootRestore.view p.a.out true` (`ServiceLoaded.Entries`)
and lane B's guest RAM is `p.a.out.m.mem` (`Pair.inherited`). On `M`:
* `entry_record`: `M (token true + 8) = jobCR3 b .b`.
* `entry_tables`: `ByteTables b M`.
* `entry_cs`/`entry_rip`: the real restore's success with `cpl r = 3`,
  `r.rip = 0x200002` forces frame slot 18 `% 4 = 3` and slot 17 `= 0x200002`.
So `ready_entry`: the B path on the real entry memory with the dispatched RAX
reaches `Ready b .b`, CR3 `jobCR3 b .b`, CPL 3, and IRET user state equal to
the actually saved frame words (RIP `0x200002`).

Relation to `both`: `agree_record`/`agree_tables` show `M` and
`both p.d.out q qB` agree on every cell the path reads besides the frame
(both job record words and all table cells). The frame words differ by design:
`M` holds B's real saved frame, `both` the model `wordB`. So the real entry
memory does not equal `both`. It replaces it.

Remaining gaps:
1. The pilot's checked `ServicePilotEnter` publish site still loads `token false`.
   The B selection used here is the dispatch wrapper's, whose resume target is
   `BootRestore.execute` (the `BootTSS`/`X86Trap` model), not the
   `ServicePilotEnter`/`pathT` bytes. The two consume the same `resumeAt`
   record and the same frame memory, but no theorem identifies the
   dispatch wrapper's RESUME with `pathT`'s instruction sequence.
2. GPRs: `popAt` on `M` gives B's saved words. Equality with `r.gpr` of the
   real restore is not proved here, nor any `wordB`-style per-register value
   (those depend on B's guest run). -/
namespace FormLang.Architecture.ServicePilotTenantBPublish
open Backend.X64 Guest BootPair ServiceRun ServiceCertificate ServiceHandoff ServiceReuse
open X86 Sys.KBootPages BootCacheLive BootCacheWalk ServicePilotTlb ServicePilotFrame
  ServicePilotIretLink ServicePilotTableBridge ServicePilotTenantB
  ServicePilotGprRestore ServicePilotPopXlate ServicePilotXlateBridge ServicePilotTlbReuse
open BootInterrupt (regs frame)
open Sys.X86Trap (St cpl)
open Backend.X64Trap (runBytes bytes)

/-- `pathT` at any RAX equal to `token true` is `pathB`. -/
theorem pathT_token {b : ByteArray} {rax : Nat} (h : rax = token true) (raw : Nat → Nat)
    (k : MSt) : pathT b rax raw k = pathB b raw k := by
  subst h; rfl

/-! ### The real restore pins slots 17 and 18 -/

private theorem decoded {b : ByteArray} (cert : PairedImage.accept b = true) (s : St) :
    BootRestore.execute b s = (Sys.X86Trap.run (Sys.X86Trap.pops regs) s).bind
      (fun post => Sys.X86Trap.term .iretq {post with rsp := post.rsp+2}) := by
  have pops : runBytes 15 (bytes (Backend.X64Trap.restore Backend.X64Trap.bootRegs)) s =
      Sys.X86Trap.run (Sys.X86Trap.pops regs) s :=
    (Backend.X64Trap.bytes_execute (Backend.X64Trap.restore Backend.X64Trap.bootRegs) s).trans
      (Backend.X64Trap.run_restore Backend.X64Trap.bootRegs s)
  unfold BootRestore.execute
  rw [PairedImage.restore_site cert]
  have popBytes : (PairedImage.restoreBytes.extract 10 33).data.toList =
      bytes (Backend.X64Trap.restore Backend.X64Trap.bootRegs) := by decide +kernel
  have retBytes : (PairedImage.restoreBytes.extract 37 39).data.toList =
      bytes [.iretq] := by decide +kernel
  have ret (t : St) : runBytes 1 (bytes [.iretq]) t = Sys.X86Trap.term .iretq t := by
    simpa [Backend.X64Trap.runOps, Backend.X64Trap.eval] using
      Backend.X64Trap.bytes_execute [.iretq] t
  simp only [popBytes, retBytes, pops, ret]
  rfl

private theorem idx : ∀ j : Fin 15, regs.idxOf (regs.getD j.val 0) = j.val := by decide +kernel

/-- Any successful restore returns with CS and RIP read from frame slots 18 and 17. -/
theorem execute_iret {b : ByteArray} (cert : PairedImage.accept b = true) {s u : St}
    (h : BootRestore.execute b s = some u) :
    u.cs = s.mem (s.rsp + 18) ∧ u.rip = s.mem (s.rsp + 17) := by
  obtain ⟨g, pr, -, -⟩ := Sys.X86Trap.run_pops regs
    (fun q => s.mem (s.rsp + 15 - 1 - regs.idxOf q)) s []
    (fun i hi => by
      have := idx ⟨i, hi⟩
      simp only at this
      rw [this]; rfl)
  rw [List.append_nil, Sys.X86Trap.run] at pr
  rw [decoded cert, pr] at h
  change Sys.X86Trap.term .iretq {s with gpr := g, rsp := s.rsp + 15 + 2} = some u at h
  simp only [Sys.X86Trap.term] at h
  split at h
  · cases h
    exact ⟨rfl, rfl⟩
  · cases h

theorem view_slot (y : XSt) (i : Bool) (s : St) (k : Nat) (hk : k ≠ 20) :
    (BootRestore.view y i s).mem ((BootRestore.view y i s).rsp + k) = y.m.mem (frame i + 8*k) := by
  have al : 8*(frame i / 8) = frame i := by cases i <;> decide
  simp only [BootRestore.view, show frame i / 8 + k = frame i / 8 + 20 ↔ k = 20 by omega, hk,
    ite_false, Nat.mul_add, al]

/-! ### B's entry memory in the loaded pilot -/

variable {b : Image} {uart : Receipt.Bytes} {B : Nat} {lsr : Nat → Nat}

section Loaded
variable (ok : ServiceCapstone.check b = some uart)
  {p : Pair b B lsr} {scratch : Sys.X86Trap.St} {gf : Nat → Nat}
  {retire : BootInterrupt.Hook} (run : ServiceLoaded.Result p uart scratch gf retire)

include run in
/-- Premise 1 from the run: lane A's dispatch publishes `token true`. -/
theorem selected : p.a.out.r 0 = token true := run.post.selected

include run in
theorem select_b (raw : Nat → Nat) (k : MSt) :
    pathT b (p.a.out.r 0) raw k = pathB b raw k :=
  pathT_token (selected run) raw k

include ok run in
theorem entry_record (t : Bool) :
    p.a.out.m.mem (token t + 8) = jobCR3 b (if t then .b else .a) := by
  obtain ⟨u,x,y,z,v,x',y',z',w,_,rt,_,mem,_⟩ := run.entries
  rw [ServicePilotRecordLink.rec_lane_cells ok p.a (ServicePilotRecordLink.rec_of t), mem,
    ServicePilotRecordLink.rec_roundtrip_cells rt (ServicePilotRecordLink.rec_of t),
    ServicePilotRecordLink.record_image]

include ok run in
theorem entry_tables : ByteTables b p.a.out.m.mem := by
  obtain ⟨u,x,y,z,v,x',y',z',w,_,rt,_,mem,_⟩ := run.entries
  exact ServicePilotTableRun.transport (ServicePilotTableBridge.byteTables_image b)
    (fun _ c => by
      rw [ServicePilotTableRun.lane_cells ok p.a c, mem]
      exact ServicePilotTableRun.roundtrip_cells rt c)

include ok run in
/-- The real B restore from `p.a.out` pins frame slots 17 and 18. -/
theorem entry_frame :
    p.a.out.m.mem (frame true + 8*17) = 0x200002 ∧ p.a.out.m.mem (frame true + 8*18) % 4 = 3 := by
  obtain ⟨u,x,y,z,v,x',y',z',w,r,_,_,_,ex,rip,cp,_⟩ := run.entries
  have cert := ServicePilotReadyClose.paired ok
  obtain ⟨c, i⟩ := execute_iret cert ex
  rw [view_slot _ _ _ 18 (by decide)] at c
  rw [view_slot _ _ _ 17 (by decide)] at i
  refine ⟨i ▸ rip, ?_⟩
  rw [← c]; exact cp

include ok run in
/-- The entry memory agrees with `both` on both job record words. -/
theorem agree_record (q qB : Request) (small : q.count ≤ 256) (smallB : qB.count ≤ 256)
    (t : Bool) : p.a.out.m.mem (token t + 8) = (both p.d.out q qB).m.mem (token t + 8) := by
  rw [entry_record ok run t, both_record ok run q qB small smallB t]

include ok in
/-- The entry memory agrees with `both` on every table cell. -/
theorem agree_tables (q qB : Request) (small : q.count ≤ 256) (smallB : qB.count ≤ 256)
    {a : Nat} (c : ServicePilotTableRun.Cell a) :
    p.a.out.m.mem a = (both p.d.out q qB).m.mem a := by
  have r := ServicePilotTableRun.cell_range c
  rw [both, buildB_frame _ qB smallB a (by omega),
    ServicePilotRecordLink.build_frame _ q small a (by omega),
    ServicePilotTableRun.pair_cells ok p c, ← ServicePilotTableRun.lane_cells ok p.a c]

end Loaded

/-- Tenant B entered from the pilot's real dispatch and real entry memory:
RAX is the dispatched `p.a.out.r 0`, raw memory is `p.a.out.m.mem`, and the
user frame is the saved one (no `buildB`, no RAX premise). -/
theorem ready_entry (ok : ServiceCapstone.check b = some uart)
    (enter : ServicePilotEnter.check b)
    {p : Pair b B lsr} {scratch : Sys.X86Trap.St} {gf : Nat → Nat}
    {retire : BootInterrupt.Hook} (run : ServiceLoaded.Result p uart scratch gf retire) (r : Nat) :
    let raw := p.a.out.m.mem
    let k := ServicePilotReadyDerive.supervisor b raw .b
    let w := fun i => raw (frame true + 8*i)
    ∃ s u, pathT b (p.a.out.r 0) raw k = some (s, u) ∧ pathB b raw k = some (s, u) ∧
      restorePathB b raw k = some ({s with reg := popAt raw (frame true) regs.reverse 0 s.reg}, u) ∧
      restoreXB b raw k = restorePathB b raw k ∧ restoreLB b raw r k = restorePathB b raw k ∧
      Ready b .b s ∧ s.cr3 = jobCR3 b .b ∧ s.cpl = 3 ∧ s.mem = k.mem ∧
      u = ⟨w 17, w 18, w 19, w 20, w 21⟩ ∧ u.1 = 0x200002 ∧ u.2 % 4 = 3 := by
  intro raw k w
  have cert := ServicePilotReadyClose.paired ok
  have pages := pages_of ok
  have bytes := entry_tables ok run
  obtain ⟨f17, f18⟩ := entry_frame ok run
  obtain ⟨s, u, h, rd, c, l, m, hu⟩ := path_readyB cert enter raw k w
    (entry_record ok run true) (fun _ _ _ => rfl) f18
    (ServicePilotReadyClose.supervisor_tables bytes .b)
    (ServicePilotReadyClose.supervisor_noGlobal _ .b)
  refine ⟨s, u, (select_b run raw k).trans h, h, by simp only [restorePathB, h, Option.map_some],
    restoreXB_eq pages raw k, restoreLB_eq pages bytes r k, rd, c, l, m, hu, ?_, ?_⟩
  · rw [hu]; exact f17
  · rw [hu]; exact f18

end FormLang.Architecture.ServicePilotTenantBPublish
