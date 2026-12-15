import FormLang.Architecture.ServicePilotSiteRun
import FormLang.Architecture.BootRestore

/-! A live A tick with B disabled. The dispatcher stops on RET, which is
executed once by the projected pilot reload. -/
namespace FormLang.Architecture.ServicePilotTickDispatch
open Backend.X64 X86 BootPair BootCallSite
open ServicePilotWitnessElf (pilot)
open ServicePilotPublishB (pilotSite)

/-- Outside the save area, return slot and dispatcher output cells. -/
def Outside (a : Nat) : Prop :=
  (a < BootWrapped.stack false - 48 ∨ BootWrapped.stack false + 8 ≤ a) ∧
    a ≠ 8*result ∧ a ≠ 8*slot false

structure Result (x z : XSt) : Prop where
  decoded : BootCallSite.decode (pilot.extract 0x1310 0x1337) = some pilotSite
  pinned : pilot.extract (pilotSite.callee - 0x100000 + 0x1000) 0x16b9 =
    ⟨Dispatch.expected.toArray⟩
  path : XSteps Dispatch.program 0 (issue pilotSite x) 24 z 21
  saved : z.m.mem (z.r RSP) = pilotSite.returnPC
  selected : (reload pilotSite z).r 0 = token false
  next : nextPC pilotSite z = 0x100337
  retained : BootRestore.Retained false x (reload pilotSite z)
  record : (reload pilotSite z).m.mem (token false + 8) = x.m.mem (token false + 8)
  budget : (reload pilotSite z).m.mem (token false + 40) = x.m.mem (token false + 40)
  peer : (reload pilotSite z).m.mem 0x113000 = x.m.mem 0x113000
  outside : ∀ a, Outside a → (reload pilotSite z).m.mem a = x.m.mem a
  stable : Dispatch.Low.Stable x (reload pilotSite z)

private theorem read_stable (a : XSt) (hit : Dispatch.Low.Hit a.m (a.m.reg 0) false) :
    Dispatch.Low.Stable a (exec1 (.ld 0 0) a) := by
  simp only [exec1, x86, X86.step, Dispatch.Low.translate hit]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem ret_set (z : XSt) (a : Nat) : Dispatch.Low.Stable z ((exec1 .ret z).set 0 a) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem test_stable (v : XSt) : Dispatch.Low.Stable v (exec1 (.test 0) v) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem reload_stable {z : XSt} {c : Site} (hit : Dispatch.Low.Hit z.m c.reload false) :
    Dispatch.Low.Stable z (reload c z) := by
  let a := (exec1 .ret z).set 0 c.reload
  have pre := ret_set z c.reload
  have step : Dispatch.Low.Hit a.m (a.m.reg 0) false := by
    rw [show a.m.reg 0 = c.reload by rfl]
    exact pre.hit hit
  unfold reload
  exact pre.trans ((read_stable a step).trans (test_stable _))

theorem run {x : XSt} (ready : BootCallSite.Ready x false true)
    (zero : x.m.mem 0x113000 = 0) : ∃ z, Result x z := by
  obtain ⟨dec, -, -, -, -, pin⟩ := ServicePilotSiteRun.site
  obtain ⟨args, d, p, v, e, sv, mem⟩ := ServicePilotSiteRun.entered ready
  obtain ⟨-, -, -, ra, -, read⟩ := BootCallSite.prepare ready
  have sp := (BootCallSite.issued ready).2.1
  have ctx := (BootCallSite.issued ready).2.2.2.2
  rw [← ServicePilotSiteRun.issue_eq] at ra read sp ctx
  generalize hs : issue pilotSite x = s at args d p v e sv mem ra read sp ctx
  have cur : s.r 7 = slot false := args.1
  have disabled : s.m.mem (8*s.r 6) = 0 := by
    rw [p, mem, X86.upd, ite_eq_right (by decide)]
    exact zero
  obtain ⟨z, path, -, -, -, addr, -, out, st⟩ := Dispatch.Low.wrapped_stable e _ sv
  rw [disabled] at path
  have held : z.m.mem pilotSite.reload = token false := by
    have far := e.destOut
    rw [d] at far
    change z.m.mem (8*result) = _
    rw [out _ far, Dispatch.Low.writes, d, X86.upd, ite_eq_left rfl, disabled, v]
    rfl
  have hit : Dispatch.Low.Hit z.m pilotSite.reload false := st.hit read
  obtain ⟨rax, pc⟩ := ServicePilotPublishB.publish (c := pilotSite) (z := z) hit
  rw [held, ite_eq_right (by decide)] at pc
  have keep (a : Nat) (ha : Outside a) :
      (reload pilotSite z).m.mem a = x.m.mem a := by
    obtain ⟨bound, res, job⟩ := ha
    have stack : a ≠ BootWrapped.stack false := by omega
    have far : Dispatch.Low.Outside s a := by
      rw [Dispatch.Low.Outside, sp]; exact bound
    rw [BootRestore.reload_memory (c := pilotSite) (z := z) hit, out a far,
      Dispatch.Low.writes, cur, d, mem]
    simp only [X86.upd, ite_eq_right res, ite_eq_right job, ite_eq_right stack]
  rw [← hs] at path
  exact ⟨z, dec, pin, path, addr.trans ra, rax.trans held, pc,
    BootRestore.dispatch_retains ready path false, keep _ (by unfold Outside; decide),
    keep _ (by unfold Outside; decide), keep _ (by unfold Outside; decide), keep,
    ctx.trans (st.trans (reload_stable (c := pilotSite) hit))⟩

#print axioms run

end FormLang.Architecture.ServicePilotTickDispatch
