import FormLang.Architecture.ServiceResidentRingTable
import FormLang.Architecture.ServiceResidentRingWarm

/-! The two checked sites load the same arguments but have different return
PCs. Model their data effects (including the four-byte idle spill), push the
actual return PC, then enter the translated native scheduler. The caller
projection assumes uninterrupted sequential execution, intact code, valid
supervisor context and the two cached translations supplied by prime. -/
namespace FormLang.Architecture.ServiceResidentWitnessElf.Scheduler
open Backend.X64 Sys.KReady Sys.KReady.Progress Sys.Kernel
open Sys.KReady.X64 (view addr Slot Native outside)
open Dispatch.Low (Hit Stable)

variable {x y z : XSt} {m p i a : Nat} {s : Site}

/-- Private frame of the controller and scheduler. Only the CALL word,
six save slots and low half of the idle spill can change outside GP. -/
def Private (a : Nat) := (0x11af58 ≤ a ∧ a < 0x11af90) ∨ a = 0x11af98

structure Frame (x y : XSt) : Prop where
  sp : y.r RSP = x.r RSP
  keep : ∀ a, ¬GP a → ¬Private a → y.m.mem a = x.m.mem a

theorem Frame.trans (xy : Frame x y) (yz : Frame y z) : Frame x z :=
  ⟨yz.sp.trans xy.sp, fun a h k => (yz.keep a h k).trans (xy.keep a h k)⟩

/-- R13W is the separate outstanding mask. The initial MOV zero-extends
and every clear changes only its low half. -/
structure Active (x : XSt) (p m : Nat) : Prop extends Table x p m where
  mask : x.r 13 = m

/-- At the first probe, R13D holds the selected mask. MOV R14D,ECX
at 0x11e53e saves the zero result of the accepted subset test. The
linked input check and this specialization are related in AbortMask. -/
def activate (x : XSt) (m : Nat) := ((mark x m).set 13 m).set 14 0

theorem activate_table (t : Table x p 0) (sm : m < 2^16) : Active (activate x m) p m :=
  ⟨(marked t sm).transport (fun _ _ => rfl), by simp [activate]⟩

theorem activate_frame (x : XSt) (m : Nat) : Frame x (activate x m) :=
  ⟨by simp [activate,RSP,mark_regs],fun a ha _ => mark_frame _ _ a ha⟩

def spill (s : Site) (x : XSt) : XSt := match s with
  | .probe => x
  | .idle => x.setM 0x11af98 (x.m.mem 0x11af98 / 2^32 * 2^32 + x.r 14 % 2^32)

def arguments (s : Site) (x : XSt) := ((prime (spill s x)).set 6 64).set 7 16

def enter (s : Site) (x : XSt) := BootCallSite.call (arguments s x) (s.pc + 5)

structure Entered (s : Site) (x : XSt) : Prop where
  sp : (enter s x).r RSP = 0x11af88
  size : (enter s x).r 7 = 16
  off : (enter s x).r 6 = 64
  live : (enter s x).r 13 = x.r 13
  df : (enter s x).df = false
  ra : (enter s x).m.mem ((enter s x).r RSP) = s.pc+5
  keep : ∀ a, ¬Private a → (enter s x).m.mem a = x.m.mem a
  gp : ∀ a, GP a → ∀ w, Hit (enter s x).m a w
  stack : ∀ a, 0x11af58 ≤ a → a < 0x11af90 → ∀ w, Hit (enter s x).m a w

theorem enteredWithFlag (s : Site) (sp : x.r RSP = 0x11af90) :
    Entered s x ∧ (enter s x).r 14 = x.r 14 := by
  have same : (spill s x).r = x.r := by cases s <;> rfl
  have pre : (arguments s x).r RSP - 8 = 0x11af88 := by
    change (spill s x).r RSP - 8 = _; rw [same,sp]
  have w := warm (spill s x)
  have push : Hit (arguments s x).m ((arguments s x).r RSP - 8) true := by
    rw [pre]; exact w.stack _ (by decide) (by decide) true
  obtain ⟨rsp,regs,df,mem,stable⟩ := BootCallSite.call_step _ (s.pc+5) push
  rw [pre] at rsp mem
  refine ⟨?_,(regs 14 (by decide)).trans (congrFun same 14)⟩
  refine ⟨rsp,regs 7 (by decide),regs 6 (by decide),?_,df,?_,?_,?_,?_⟩
  · exact (regs 13 (by decide)).trans (congrFun same 13)
  · unfold enter; rw [rsp,mem]; simp [X86.upd]
  · intro a away
    unfold Private at away
    unfold enter
    rw [mem,X86.upd,ite_eq_right (show a ≠ 0x11af88 by omega)]
    change (spill s x).m.mem a = _
    cases s
    · rfl
    · exact ite_eq_right (show a ≠ 0x11af98 by omega)
  · exact fun a h b => stable.hit (w.gp a h.1 h.2 b)
  · exact fun a l h b => stable.hit (w.stack a l h b)

theorem entered (s : Site) (sp : x.r RSP = 0x11af90) : Entered s x :=
  (enteredWithFlag s sp).1

#print axioms enteredWithFlag

theorem Entered.table (e : Entered s x) (t : Table x p m) : Table (enter s x) p m :=
  t.transport (fun a h => e.keep a (by unfold GP at h; unfold Private; omega))

private theorem Entered.slot (e : Entered s x) (ha : a < 512)
    (word : (view (enter s x)).mem a < W) : Slot (enter s x) a := by
  have gp : GP (addr a) := by unfold GP addr Sys.KReady.X64.base; omega
  refine ⟨e.gp _ gp false,word,.inr ?_⟩
  rw [e.sp]; unfold GP at gp; omega

theorem Entered.entry (e : Entered s x) (t : Table x (Sys.Kernel.rec i) m) (hi : i < 16) :
    Sys.KReady.X64.Entry (enter s x) 16 i := by
  have u := e.table t
  refine ⟨e.size,by decide,u.links,hi,u.cursor,e.slot (by decide) ?_,
    e.gp _ (by unfold GP; decide) true,?_,?_,by rw [e.sp]; decide,?_,?_⟩
  · rw [u.cursor]; unfold Sys.Kernel.rec TT; omega
  · intro j hj
    apply e.slot (by unfold Sys.Kernel.rec TT; omega)
    rw [u.links j hj]; unfold Sys.Kernel.rec TT; omega
  · intro j hj
    rw [e.off]; apply e.slot (by unfold Sys.Kernel.rec TT; omega)
    change flag (view (enter s x)).mem 64 j < W
    rw [u.flags j hj]; exact Nat.lt_of_le_of_lt (flag_bound m j) (by decide)
  · intro k hk w; rw [e.sp]; exact e.stack _ (by omega) (by omega) w
  · rw [e.sp]; exact e.stack _ (by decide) (by decide) false

/-- Includes the observed return slot rather than assuming a continuation.
The last PC is the body RET. Its register effect is the state's final step. -/
structure Returned (s : Site) (x y : XSt) (m : Nat) (c : Call) : Prop where
  site : ServiceResidentImage.target resident s.pc = some 0x11ec40 ∧
    s.args resident = (16,64) ∧ Invoke.Decodes Sys.KReady.X64.program
      (resident.extract 0x18c40 0x18cef).data.toList
  path : ∃ u w, Native (enter s x) w u c.cost (22+16*c.probes) ∧
    w.m.mem (w.r RSP) = s.pc+5 ∧ y = exec1 .ret w
  rax : y.r 0 = c.output.regs 20
  cur : (view y).mem CUR = c.output.mem CUR
  mask : y.r 13 = m
  frame : Frame x y
  other : ∀ a, GP a → a ≠ addr CUR → y.m.mem a = x.m.mem a

variable {c : Call}

theorem finish {u : Isa.MSt} {w : XSt}
    (e : Entered s x) (sp : x.r RSP = 0x11af90) (live : x.r 13 = m)
    (run : Native (enter s x) w u c.cost (22+16*c.probes))
    (rax : u.regs 20 = c.output.regs 20) (cursor : u.regs 17 = c.output.mem CUR) :
    Returned s x (exec1 .ret w) m c := by
  have keep (a : Nat) (h : ¬Private a) (ne : a ≠ addr CUR) : w.m.mem a = x.m.mem a := by
    apply Eq.trans _ (e.keep a h)
    apply run.frame _ _ ne
    unfold outside; rw [e.sp]; unfold Private at h; omega
  refine ⟨linked.site s,⟨u,w,run,run.slot.trans e.ra,rfl⟩,?_,run.cursor.trans cursor,?_,
    ⟨?_,?_⟩,?_⟩
  · exact run.rax.trans rax
  · exact (run.preserved 13 (by decide)).trans (e.live.trans live)
  · simp [exec1,run.sp,e.sp,sp]
  · intro a off h; exact keep a h (fun ha => off (ha.symm ▸ (by unfold GP; decide : GP (addr CUR))))
  · intro a gp ne; exact keep a (by unfold GP at gp; unfold Private; omega) ne


end FormLang.Architecture.ServiceResidentWitnessElf.Scheduler
