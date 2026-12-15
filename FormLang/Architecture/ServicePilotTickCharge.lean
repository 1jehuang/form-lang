import FormLang.Architecture.ServicePilotPrefixTimer
import FormLang.Architecture.ServiceResume

/-! Only the continuing timer branch agrees with this projected handler here.
Neither hook is evaluated. No return from pilot retirement is assumed. -/
namespace FormLang.Architecture.ServicePilotTickCharge
open Backend.X64 BootInterrupt ServicePilotPrefixTimer
open BootPair (token)
open ServicePilotWitnessElf (pilot)
open ServicePilotDeliveredAD (OffTables primeAD_off)
open ServiceResume (silent)

structure Charged (irq w : XSt) : Prop where
  handle : ServicePilotHandler.handle pilot irq = some ⟨.dispatch, true, 2⟩
  handler : ∀ trace service : Hook, BootInterrupt.handler trace service irq = some w
  ready : BootCallSite.Ready w false true
  budget : w.m.mem (token false + 40) = 2
  record : w.m.mem (token false + 8) = irq.m.cr3
  alone : w.m.mem 0x113000 = 0
  retained : BootRestore.Retained false (save irq) w

private theorem save_root {x : XSt} (inc : Incoming x false) : (save x).m.cr3 = x.m.cr3 := by
  have sp : (cld x).r RSP = frame false + 120 := inc.sp
  have bound : 8 * regs.length ≤ (cld x).r RSP := by rw [sp]; decide
  refine (Dispatch.Low.pushes regs (cld x) (by decide) bound ?_).2.2.2.cr3
  intro k hk
  rw [sp]
  change k < 15 at hk
  apply same_page (inc.stackPage true)
  · have low : frame false + 120 < X86.KBASE := by decide
    omega
  · unfold X86.vpn
    have base : frame false / 4096 = BootWrapped.stack false / 4096 := by decide
    have top : (frame false + 120) / 4096 = BootWrapped.stack false / 4096 := by decide
    omega

private theorem continuing {x : XSt} (inc : Incoming x false)
    (projected : ServicePilotHandler.handle pilot x = some ⟨.dispatch, true, 2⟩)
    (irq : x.m.mem (x.r RSP) = 32) (live : decision x false = true)
    (three : x.m.mem (token false + 40) = 3) (zero : x.m.mem 0x113000 = 0) :
    ∃ w, Charged x w := by
  obtain ⟨w, call, ready, slots⟩ := to_call inc silent silent
  rw [live] at ready
  have alone : w.m.mem 0x113000 = 0 := (slots true).trans zero
  obtain ⟨cs, rsp, root⟩ := guards call
  have saved := save_correct inc
  have eq := (classify_saved saved silent).2.1
  generalize hy : save x = y at saved eq rsp root
  let a := y.set 3 (y.m.mem current)
  have job : a.r 3 = token false := saved.active
  have vec : a.m.mem (a.r RSP+120) = 32 := by
    rw [show a.r RSP = frame false from saved.sp]; exact (saved.fields 0).trans irq
  have path : route a = .timer := ite_eq_left vec
  have choose : keep (a.m.mem (a.r RSP+120)) (a.m.mem (a.r 3+40))
      (continuation a.m.mem (a.r RSP)) = true := by
    unfold a at path
    simp only [path, ite_true] at eq
    exact eq.trans live
  have nz : (classify a).r 2 ≠ 0 := by
    simp only [classify, set_r, ite_true, choose]; rw [job]; decide
  have runAll (trace service : Hook) : handler trace service x = some (classify a) := by
    unfold handler
    rw [hy]
    change a.r RSP = a.r 3 + 0x3f50 at rsp
    change a.m.cr3 = a.m.mem (a.r 3+8) at root
    unfold a at rsp root path
    simp only [cs, rsp, root, path, beq_self_eq_true, ite_true]
    change some (finish service (classify a)) = _
    rw [finish, ite_eq_right nz]
  have same := Option.some.inj ((runAll silent silent).symm.trans call)
  rw [← same] at ready alone
  refine ⟨_, projected, runAll, ready, ?_, ?_, alone, ?_⟩
  · simp only [classify, set_mem, charge, vec, ite_true, XSt.setM, X86.upd, job]
    change BootInterrupt.dec (y.m.mem (token false + 40)) = 2
    rw [saved.budget, three]; rfl
  · have ne : token false + 8 ≠ token false + 40 := by decide
    simp only [classify, set_mem, charge, vec, ite_true, XSt.setM, X86.upd, job, ite_eq_right ne]
    exact saved.cr3.trans (hy ▸ save_root inc : y.m.cr3 = x.m.cr3)
  · rw [hy]
    intro k _
    have ne : frame false + 8*k ≠ a.r 3+40 := by
      have lt : token false + 40 < frame false := by decide
      rw [job]; omega
    simp only [classify, set_mem, charge, vec, ite_true, XSt.setM, X86.upd, ite_eq_right ne]
    rfl

theorem run {mem u y pc k gf irr} (p : Prefix mem u y pc k)
    (d : Delivered y (view mem u y pc) gf irr) (zero : y.m.mem 0x113000 = 0) :
    ∃ w, Charged (entry y (view mem u y pc) gf) w := by
  let x := entry y (view mem u y pc) gf
  have off : OffTables (token false + 40) ∧ OffTables 0x113000 := by
    constructor <;> intro t <;> cases t <;>
      simp [ServicePilotDenied.TableByte, Sys.KBootPages.root, token]
  have three : x.m.mem (token false + 40) = 3 := by
    simp [x, entry, install, current, ServicePilotDenied.frame_val, token]
    exact (primeAD_off p.ready false off.1).trans p.budget
  have z : x.m.mem 0x113000 = (supervisor y).m.mem 0x113000 := by
    simp [x, entry, install, current, ServicePilotDenied.frame_val]
  refine continuing d.incoming ?_ rfl ?_ three (z.trans ((primeAD_off p.ready false off.2).trans zero))
  · rw [d.handle, p.budget]; rfl
  · unfold decision
    rw [three]
    simp [entry, install, current, ServicePilotDenied.frame_val, XSt.r, X86.upd,
      BootGate.trap, BootGate.vector, p.valid]
    rfl

#print axioms run
end FormLang.Architecture.ServicePilotTickCharge
