import FormLang.Architecture.ServicePilotLoadedRun
import FormLang.Backend.X64DispatchWrapper

/-! The dispatcher's runtime store to `next` (0x101130) on the real pilot, composed
with `ServicePilotLoadedRun.published_staged`.

`ServicePilotLoadedRun.next_cold` shows `next` is 0 in the loaded image, so the
publish site at 0x100326 reads `token true` only after a store. In the pilot
(objdump of `ServicePilotWitnessElf.pilot`) the only writer of 0x101130 is
`form_dispatch` at VA 0x100670 (file 0x1670, 73 bytes), called from the
dispatch site 0x100310..0x100326 with `RCX = 0x101130 >> 3`, `RDI = cur >> 3`,
`RSI = [cur+0x10] >> 3`, `RDX` = current token or 0. Its body writes
`[8*RDI] := RDX` then `[8*RCX] := pick RDX [8*RSI]`.

Results:
* `pinned`: the 73 pilot bytes at 0x1670 are exactly `Dispatch.expected`, the
  bytes the verified encoder emits for `Dispatch.program` (`Dispatch.encoded`,
  `Dispatch.decoded`), so the projected x86 run of `Dispatch.program` is the run
  of the real pilot bytes.
* `site_rcx`: the dispatch site bytes in the pilot load `ECX = 0x101130` and
  shift by 3, i.e. `RCX = BootPair.result`; the CALL targets 0x100670.
* `stores`: from a `WrappedEntry` with `RCX = result` and the selection
  `pick RDX [8*RSI] = token true`, the run of `Dispatch.program` to RET, and
  then RET, leaves `next` = `token true` and a translated read of `next`
  (`Low.Hit`, derived from the entry write hit, not assumed).
* `stores_parked`/`stores_resume`: the two ways B is selected (peer word holds
  `token true`, or peer word 0 and RDX = `token true`).
* `published`: `published_staged` with the `hit`/`held` premises replaced by the
  dispatcher run: B ready on the loaded pilot, the publish site branching to
  `resume`, RAX the dispatcher's stored value.

Remaining premises: `WrappedEntry` (stack and the three data translations
cached with permissions, RSP frame disjointness, `cur ≠ peer`), the SysV entry
predicate, `RCX = result` (justified by `site_rcx` but not run through the
caller's MOV/SHR), the selection fact on RDX/peer word, `q.count ≤ 256`,
`Resume q`. The caller's MOV/SHR/CALL and the publish site are not composed as
one instruction trace from the pilot bytes. -/
namespace FormLang.Architecture.ServicePilotNextStore
open Backend.X64 Backend.X64.Dispatch.Low X86 ServicePilotTenantB
open Architecture.BootDispatch (pick)
open BootPair (token result)
open BootCacheWalk (Ready)
open BootInterrupt (frame)
open Sys.KBootPages (jobCR3)
open ServicePilotSlot17 (Resume)
open ServicePilotWitnessElf (pilot pilotView)
open ServicePilotLoadedRun (loadedSt)

/-- The pilot's `form_dispatch` bytes are the verified encoder output. -/
theorem pinned : pilot.extract 0x1670 0x16b9 = ⟨Dispatch.expected.toArray⟩ := by
  rw [pilotView.extract]; decide +kernel

/-- `MOV ECX,0x101130; SHR RCX,3` at 0x100310/0x10031d and `CALL 0x100670`. -/
theorem site_rcx :
    pilot.extract 0x1310 0x1315 = ⟨#[0xb9, 0x30, 0x11, 0x10, 0x00]⟩ ∧
    pilot.extract 0x131d 0x1321 = ⟨#[0x48, 0xc1, 0xe9, 0x03]⟩ ∧
    pilot.extract 0x1321 0x1326 = ⟨#[0xe8, 0x4a, 0x03, 0x00, 0x00]⟩ ∧
    0x101130 >>> 3 = result ∧ 0x100326 + 0x34a = 0x100670 := by
  simp only [pilotView.extract]; decide +kernel

theorem readable {m : MSt} {a : Nat} (h : Hit m a true) : Hit m a false := by
  obtain ⟨lo, f, look, _, perm, addr⟩ := h
  refine ⟨lo, f, look, rfl, ?_, addr⟩
  simp [X86.allowed] at perm ⊢
  grind

/-- The dispatcher run stores the selection to `next`; after RET `next` holds
`token true` and is a translated read. -/
theorem stores {s : XSt} (e : WrappedEntry s) (rip : UInt64)
    (he : Hardware.SysVLeaf.entry (proj s rip)) (rcx : s.r 1 = result)
    (sel : pick (s.r 2) (s.m.mem (8*s.r 6)) = token true) :
    let ra := UInt64.ofNat (s.m.mem (s.r RSP))
    ∃ z, XSteps Dispatch.program 0 s 24 z (7 + Dispatch.ticks (s.m.mem (8*s.r 6)) + 6) ∧
      Hardware.SysVLeaf.returned (proj s rip) (proj (exec1 .ret z) ra) ra ∧
      (exec1 .ret z).m.mem (8*result) = token true ∧
      Hit (exec1 .ret z).m (8*result) false := by
  intro ra
  obtain ⟨z, run, -, -, -, -, ret, out, hits⟩ := wrapped e rip he
  refine ⟨z, run, ret, ?_, ?_⟩
  · change z.m.mem (8*result) = _
    have o := e.destOut
    rw [rcx] at o
    rw [out _ o, writes, rcx]
    simp [X86.upd, sel]
  · have d := e.dest
    rw [rcx] at d
    exact readable (hits _ _ d)

/-- B selected because the peer word holds `token true`. -/
theorem stores_parked {s : XSt} (e : WrappedEntry s) (rip : UInt64)
    (he : Hardware.SysVLeaf.entry (proj s rip)) (rcx : s.r 1 = result)
    (peer : s.m.mem (8*s.r 6) = token true) :
    let ra := UInt64.ofNat (s.m.mem (s.r RSP))
    ∃ z, XSteps Dispatch.program 0 s 24 z (7 + Dispatch.ticks (s.m.mem (8*s.r 6)) + 6) ∧
      Hardware.SysVLeaf.returned (proj s rip) (proj (exec1 .ret z) ra) ra ∧
      (exec1 .ret z).m.mem (8*result) = token true ∧
      Hit (exec1 .ret z).m (8*result) false :=
  stores e rip he rcx (by rw [peer, pick, ite_eq_right (by simp [token])])

/-- B selected because the peer word is 0 and RDX is `token true`. -/
theorem stores_resume {s : XSt} (e : WrappedEntry s) (rip : UInt64)
    (he : Hardware.SysVLeaf.entry (proj s rip)) (rcx : s.r 1 = result)
    (peer : s.m.mem (8*s.r 6) = 0) (rdx : s.r 2 = token true) :
    let ra := UInt64.ofNat (s.m.mem (s.r RSP))
    ∃ z, XSteps Dispatch.program 0 s 24 z (7 + Dispatch.ticks (s.m.mem (8*s.r 6)) + 6) ∧
      Hardware.SysVLeaf.returned (proj s rip) (proj (exec1 .ret z) ra) ra ∧
      (exec1 .ret z).m.mem (8*result) = token true ∧
      Hit (exec1 .ret z).m (8*result) false :=
  stores e rip he rcx (by rw [peer, pick, ite_eq_left rfl, rdx])

/-- `published_staged` with `hit`/`held` discharged by the dispatcher run. -/
theorem published {s : XSt} (e : WrappedEntry s) (rip : UInt64)
    (he : Hardware.SysVLeaf.entry (proj s rip)) (rcx : s.r 1 = result)
    (sel : pick (s.r 2) (s.m.mem (8*s.r 6)) = token true)
    (x : XSt) (ram : BootByteWalk.Bytes) (q : ServicePilotFrame.Request) (small : q.count ≤ 256)
    (res : Resume q) :
    let raw := (buildB (loadedSt pilot x ram) q).m.mem
    let k := ServicePilotReadyDerive.supervisor pilot raw .b
    let w := fun i => raw (frame true + 8*i)
    ∃ z, XSteps Dispatch.program 0 s 24 z (7 + Dispatch.ticks (s.m.mem (8*s.r 6)) + 6) ∧
      (BootCallSite.reload ServicePilotPublishB.pilotSite (exec1 .ret z)).r 0 = token true ∧
      BootCallSite.nextPC ServicePilotPublishB.pilotSite (exec1 .ret z) =
        ServicePilotPublishB.pilotSite.resumePC ∧
      ∃ st u, pathT pilot ((BootCallSite.reload ServicePilotPublishB.pilotSite
          (exec1 .ret z)).r 0) raw k = some (st, u) ∧
        Ready pilot .b st ∧ st.cr3 = jobCR3 pilot .b ∧ st.cpl = 3 ∧
        u = ⟨w 17, w 18, w 19, w 20, w 21⟩ ∧ u.1 = 0x200002 ∧ u.2 % 4 = 3 := by
  intro raw k w
  obtain ⟨z, run, -, held, hit⟩ := stores e rip he rcx sel
  obtain ⟨r, -⟩ := ServicePilotPublishB.publish (c := ServicePilotPublishB.pilotSite) hit
  obtain ⟨n, rest⟩ := ServicePilotLoadedRun.published_staged hit held x ram q small res
  exact ⟨z, run, r.trans held, n, rest⟩

end FormLang.Architecture.ServicePilotNextStore
