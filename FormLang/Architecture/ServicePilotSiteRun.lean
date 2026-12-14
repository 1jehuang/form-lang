import FormLang.Architecture.ServicePilotNextStore

/-! The pilot dispatch site 0x100310..0x100326 run from the call-site state,
composed with `ServicePilotNextStore.published`.

`ServicePilotNextStore.published` assumed a `WrappedEntry` callee state with
`RCX = result` and the selection `pick RDX [8*RSI] = token true`. Here those
are derived:

* `site`: the pilot bytes at 0x1310..0x1337 decode (`BootCallSite.decode`) to
  `pilotSite`, whose MOV ECX immediate is 0x101130 and whose CALL target is
  0x100670, the pinned `form_dispatch` bytes (`ServicePilotNextStore.pinned`).
* `issue_eq`: the projected semantics of the site prefix
  (`BootCallSite.issue`: MOV ECX,imm32; SHR RDI,3; SHR RSI,3; SHR RCX,3;
  CALL pushing 0x100326) depend only on the decoded immediate and return PC,
  so the pilot site issues exactly what the paired `service` site issues.
* `entered`: from the caller predicate `BootCallSite.Ready x i keep`
  (RDI/RSI = job tokens, RDX = `resume i keep`, RSP, DF, cached translations)
  the issued state satisfies the dispatcher ABI with `RCX = result`,
  `WrappedEntry` and the SysV entry predicate at RIP 0x100670.
* `peer_cold`: in the loaded pilot image the word at `8*slot true` (0x113000)
  is `token true` (B's slot holds B's own token in .data).
* `selected`: hence when A dispatches (`i = false`) from loaded memory, the
  selection `pick RDX [8*RSI] = token true` holds for either `keep`, read from
  the issued state's memory (the CALL push does not touch 0x113000).
* `run`: the composed theorem. From `Ready (loadedSt pilot x0 ram) false keep`
  the pilot site bytes, the pilot dispatcher run to RET, the publish bytes and
  the tenant-B restore path give RAX = `token true`, branch to `resume`
  (0x100337) and B ready on the loaded pilot.

Remaining premises of `run`, exactly:
1. `Ready (loadedSt pilot x0 ram) false keep`: RDI = token false,
   RSI = token true, RDX = resume false keep, RSP = stack false + 8, DF = 0,
   cached TLB `Hit`s for the stack page (read/write), A slot (write), B slot
   (read), `next` (read/write). The instructions before 0x100310 that set
   RDI/RSI/RDX are not run here (they are outside the requested range); the
   memory at the site is the freshly loaded image (no prior writes).
2. `q.count ≤ 256`, `Resume q` for the B restore path (as in
   `ServicePilotLoadedRun.published_staged`).
3. Model boundaries inherited: `BootCallSite.arguments`/`call` are the
   projected semantics of MOV/SHR/CALL (flags only from the last shift),
   RET and the publish LD/TEST/JZ as in `BootCallSite.reload`/`nextPC`;
   fetch, interrupts and i-cache coherence are outside the model. -/
namespace FormLang.Architecture.ServicePilotSiteRun
open Backend.X64 Backend.X64.Dispatch.Low X86 ServicePilotTenantB
open Architecture.BootDispatch (pick)
open BootPair (token result slot resume abi)
open BootCacheWalk (Ready byteImageMem)
open BootByteWalk (word)
open BootInterrupt (frame)
open Sys.KBootPages (jobCR3)
open ServicePilotSlot17 (Resume)
open ServicePilotWitnessElf (pilot pilotView)
open ServicePilotLoadedRun (loadedSt load)
open ServicePilotPublishB (pilotSite)

/-- The pilot site bytes decode to `pilotSite`; its immediate is the `next`
address and its call target is the pinned dispatcher. -/
theorem site :
    BootCallSite.decode (pilot.extract 0x1310 0x1337) = some pilotSite ∧
    pilotSite.destination = 0x101130 ∧ pilotSite.destination / 8 = result ∧
    pilotSite.callee = 0x100670 ∧ pilotSite.returnPC = 0x100326 ∧
    pilot.extract (pilotSite.callee - 0x100000 + 0x1000) 0x16b9 =
      ⟨Dispatch.expected.toArray⟩ := by
  refine ⟨ServicePilotPublishB.decoded ?_, rfl, rfl, rfl, rfl,
    ServicePilotNextStore.pinned⟩
  unfold ServicePilotPublishB.check
  rw [pilotView.extract]; decide +kernel

/-- The site prefix semantics only read the decoded immediate and return PC. -/
theorem issue_eq (x : XSt) :
    BootCallSite.issue pilotSite x = BootCallSite.issue BootCallSite.service x := rfl

/-- The issued state is a valid dispatcher entry at 0x100670 with RCX = result. -/
theorem entered {x : XSt} {i keep : Bool} (h : BootCallSite.Ready x i keep) :
    let s := BootCallSite.issue pilotSite x
    abi (view s) i keep ∧ s.r 1 = result ∧ s.r 6 = slot (!i) ∧ s.r 2 = resume i keep ∧
    WrappedEntry s ∧ Hardware.SysVLeaf.entry (proj s (UInt64.ofNat pilotSite.callee)) ∧
    s.m.mem = X86.upd x.m.mem (BootWrapped.stack i) pilotSite.returnPC := by
  intro s
  rw [show s = BootCallSite.issue BootCallSite.service x from rfl]
  obtain ⟨args, sp, df, mem, ctx⟩ := BootCallSite.issued h
  obtain ⟨e, sv⟩ := BootWrapped.entry args sp df (fun w => ctx.hit (h.page w)) (ctx.hit h.cur)
    (ctx.hit h.other) (ctx.hit (h.dest true)) (UInt64.ofNat pilotSite.callee)
  exact ⟨args, args.2.2.2, args.2.1, args.2.2.1, e, sv, mem⟩

/-- B's slot word in the loaded pilot image is B's token. -/
theorem peer_cold (ram : BootByteWalk.Bytes) : word (load pilot ram) (8*slot true) = token true := by
  rw [ServicePilotLoadedRun.cold ServicePilotLoadedRun.pilot_segments ram _ (by decide) (by decide)]
  simp only [byteImageMem, pilotView.le]
  decide +kernel

/-- A dispatching from loaded memory selects B, for either `keep`. -/
theorem selected {x0 : XSt} {ram : BootByteWalk.Bytes} {keep : Bool}
    (h : BootCallSite.Ready (loadedSt pilot x0 ram) false keep) :
    let s := BootCallSite.issue pilotSite (loadedSt pilot x0 ram)
    s.m.mem (8*s.r 6) = token true ∧ pick (s.r 2) (s.m.mem (8*s.r 6)) = token true := by
  intro s
  obtain ⟨-, -, p, -, -, -, mem⟩ := entered h
  have w : s.m.mem (8*s.r 6) = token true := by
    change (BootCallSite.issue pilotSite _).m.mem _ = _
    rw [mem, p]
    simp only [X86.upd, Bool.not_false]
    rw [ite_eq_right (by decide)]
    exact peer_cold ram
  exact ⟨w, by rw [w, pick, ite_eq_right (by simp [token])]⟩

/-- Pilot site bytes, issued call, pinned dispatcher run, RET, publish bytes and
tenant-B restore, from the A call-site state on loaded pilot memory. -/
theorem run {x0 : XSt} {ram : BootByteWalk.Bytes} {keep : Bool}
    (h : BootCallSite.Ready (loadedSt pilot x0 ram) false keep)
    (x : XSt) (ram' : BootByteWalk.Bytes) (q : ServicePilotFrame.Request) (small : q.count ≤ 256)
    (res : Resume q) :
    let s := BootCallSite.issue pilotSite (loadedSt pilot x0 ram)
    let raw := (buildB (loadedSt pilot x ram') q).m.mem
    let k := ServicePilotReadyDerive.supervisor pilot raw .b
    let w := fun i => raw (frame true + 8*i)
    BootCallSite.decode (pilot.extract 0x1310 0x1337) = some pilotSite ∧
    pilot.extract 0x1670 0x16b9 = ⟨Dispatch.expected.toArray⟩ ∧
    s.r 1 = result ∧ WrappedEntry s ∧
    ∃ z, XSteps Dispatch.program 0 s 24 z (7 + Dispatch.ticks (s.m.mem (8*s.r 6)) + 6) ∧
      (exec1 .ret z).m.mem (8*result) = token true ∧
      (BootCallSite.reload pilotSite (exec1 .ret z)).r 0 = token true ∧
      BootCallSite.nextPC pilotSite (exec1 .ret z) = 0x100337 ∧
      ∃ st u, pathT pilot ((BootCallSite.reload pilotSite (exec1 .ret z)).r 0) raw k =
          some (st, u) ∧
        Ready pilot .b st ∧ st.cr3 = jobCR3 pilot .b ∧ st.cpl = 3 ∧
        u = ⟨w 17, w 18, w 19, w 20, w 21⟩ ∧ u.1 = 0x200002 ∧ u.2 % 4 = 3 := by
  intro s raw k wd
  obtain ⟨dec, -, -, -, -, -⟩ := site
  obtain ⟨-, rcx, -, -, e, sv, -⟩ := entered h
  obtain ⟨-, sel⟩ := selected h
  obtain ⟨z, run, -, held, hit⟩ := ServicePilotNextStore.stores e _ sv rcx sel
  obtain ⟨r, -⟩ := ServicePilotPublishB.publish (c := pilotSite) hit
  obtain ⟨n, rest⟩ := ServicePilotLoadedRun.published_staged hit held x ram' q small res
  exact ⟨dec, ServicePilotNextStore.pinned, rcx, e, z, run, held, r.trans held, n, rest⟩

end FormLang.Architecture.ServicePilotSiteRun
