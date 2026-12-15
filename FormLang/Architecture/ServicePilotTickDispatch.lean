import FormLang.Architecture.ServicePilotSiteRun
import FormLang.Architecture.BootRestore

/-! A live A tick with B disabled. The dispatcher stops on RET, which is
executed once by the projected pilot reload. -/
namespace FormLang.Architecture.ServicePilotTickDispatch
open Backend.X64 X86 BootPair BootCallSite
open ServicePilotWitnessElf (pilot)
open ServicePilotPublishB (pilotSite)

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

theorem run {x : XSt} (ready : BootCallSite.Ready x false true)
    (zero : x.m.mem 0x113000 = 0) : ∃ z, Result x z := by
  obtain ⟨dec, -, -, -, -, pin⟩ := ServicePilotSiteRun.site
  obtain ⟨args, d, p, v, e, sv, mem⟩ := ServicePilotSiteRun.entered ready
  obtain ⟨-, -, -, ra, -, read⟩ := BootCallSite.prepare ready
  have sp := (BootCallSite.issued ready).2.1
  rw [← ServicePilotSiteRun.issue_eq] at ra read sp
  generalize hs : issue pilotSite x = s at args d p v e sv mem ra read sp
  have cur : s.r 7 = slot false := args.1
  have disabled : s.m.mem (8*s.r 6) = 0 := by
    rw [p, mem, X86.upd, ite_eq_right (by decide)]
    exact zero
  obtain ⟨z, path, -, -, -, addr, -, out, hits⟩ := Dispatch.Low.wrapped e _ sv
  rw [disabled] at path
  have held : z.m.mem pilotSite.reload = token false := by
    have far := e.destOut
    rw [d] at far
    change z.m.mem (8*result) = _
    rw [out _ far, Dispatch.Low.writes, d, X86.upd, ite_eq_left rfl, disabled, v]
    rfl
  have hit : Dispatch.Low.Hit z.m pilotSite.reload false := hits _ _ read
  obtain ⟨rax, pc⟩ := ServicePilotPublishB.publish (c := pilotSite) (z := z) hit
  rw [held, ite_eq_right (by decide)] at pc
  have keep (a : Nat) (ha : a = token false + 8 ∨ a = token false + 40 ∨ a = 0x113000) :
      (reload pilotSite z).m.mem a = x.m.mem a := by
    have apart : Dispatch.Low.Outside s a ∧ a ≠ 8*result ∧ a ≠ 8*slot false ∧
        a ≠ BootWrapped.stack false := by
      unfold Dispatch.Low.Outside
      rw [sp]; rcases ha with rfl | rfl | rfl <;> decide
    obtain ⟨far, res, job, stack⟩ := apart
    rw [BootRestore.reload_memory (c := pilotSite) (z := z) hit, out a far,
      Dispatch.Low.writes, cur, d, mem]
    simp only [X86.upd, ite_eq_right res, ite_eq_right job, ite_eq_right stack]
  rw [← hs] at path
  exact ⟨z, dec, pin, path, addr.trans ra, rax.trans held, pc,
    BootRestore.dispatch_retains ready path false, keep _ (.inl rfl),
    keep _ (.inr (.inl rfl)), keep _ (.inr (.inr rfl))⟩

#print axioms run

end FormLang.Architecture.ServicePilotTickDispatch
