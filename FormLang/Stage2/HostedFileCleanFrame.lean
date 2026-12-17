import FormLang.Stage2.HostedFilePhases
import FormLang.Stage2.HostedFileStat

/-! Frames for the terminal paths of `files.form`. Only slot writes,
status stores, and the two private stat regions can affect memory here.
A frame is required both on return and at *each* reached command. -/
namespace FormLang.Stage2.HostedFile
open HostPort

structure Report where
  pass : Nat
  actual : Nat
  error : Nat
  missing : Nat

def report (m : Mem) : Report := ⟨m 50005,m 50006,m 50007,m 50008⟩

def Report.fail (error : Nat) : Report := ⟨0,0,error,0⟩

def Report.success (size : Nat) : Report := ⟨1,size,0,0⟩

namespace Clean

def Away (i : Nat) : Prop :=
  (i < 9980 ∨ 9999 < i) ∧ (i < 50005 ∨ 50008 < i) ∧ (i < 54000 ∨ 54017 < i) ∧ i ≠ 55000

def Frame (s t : St) (es : List Event) : Prop := ∀ i, Away i → Keeps s t es i

def Done (p : Cursor) (s : St) (ops : List Action) (result : Report) : Prop :=
  ∃ t es, Run p s B.halt t es ∧ Records es ops ∧ Frame s t es ∧ report t.mem = result

variable {p q : Cursor} {s t u : St} {es fs : List Event} {ops more : List Action} {result : Report}

theorem Frame.trans (left : Frame s t es) (right : Frame t u fs) : Frame s u (es ++ fs) :=
  fun i off => (left i off).trans (right i off)

theorem Frame.silent (mem : ∀ i, Away i → t.mem i = s.mem i) : Frame s t [] :=
  fun i off => .silent (mem i off)

theorem Done.halt (s : St) : Done B.halt s [] (report s.mem) :=
  ⟨s,[],.refl,.nil,.silent (fun _ _ => rfl),rfl⟩

theorem Done.prepend (tail : Done q t more result) (steps : Run p s q t es)
    (rec : Records es ops) (frame : Frame s t es) : Done p s (ops ++ more) result := by
  obtain ⟨u,fs,run,record,kept,rep⟩ := tail
  exact ⟨_,_,steps.trans run,rec.append record,frame.trans kept,rep⟩

theorem Done.silent (tail : Done q t ops result) (steps : Run p s q t [])
    (mem : ∀ i, Away i → t.mem i = s.mem i) : Done p s ops result :=
  tail.prepend steps .nil (.silent mem)

theorem Done.jump (tail : Done q s ops result) (step : Run p s q s []) : Done p s ops result :=
  tail.silent step (fun _ _ => rfl)

/-- Syscalls without an output buffer. A raw error only replaces the
return slot and does not inject a new state into the guest. -/
def reply (s : St) (r : Reply) : St := serve s (sys s r).after

abbrev Plain (s : St) : Prop :=
  s.mem 9980 ≠ 5 ∧ s.mem 9980 ≠ 262 ∧ s.mem 9980 ≠ 318 ∧ s.mem 9980 ≠ 0 ∧ s.mem 9980 ≠ 17

theorem plain_keeps (a : St) (r : Reply) (plain : Plain a) {i : Nat} (off : i < 9980 ∨ 9999 < i)
    (mem : a.mem i = s.mem i) : Keeps s (reply a r) [sys a r] i := by
  have eq : (sys a r).before i = s.mem i := (ite_eq_right (show i ≠ 9999 by omega)).trans mem
  refine ⟨?_,fun e he => by cases List.mem_singleton.mp he; exact eq⟩
  change (if i = 9987 then r.rc else kernel (sys a r).before r i) = _
  rw [ite_eq_right (by omega),kernel,show (sys a r).before 9980 = a.mem 9980 from rfl,
    ite_eq_right (not_or.mpr ⟨plain.1,plain.2.1⟩),ite_eq_right plain.2.2.1,
    ite_eq_right plain.2.2.2.1,ite_eq_right plain.2.2.2.2,eq]

theorem plain_frame (a : St) (r : Reply) (plain : Plain a)
    (mem : ∀ i, Away i → a.mem i = s.mem i) : Frame s (reply a r) [sys a r] :=
  fun i off => plain_keeps a r plain off.1 (mem i off)

theorem plain_report (s : St) (r : Reply) (plain : Plain s) :
    report (reply s r).mem = report s.mem := by
  have keep (i : Nat) (hi : 9999 < i) := (plain_keeps (s := s) s r plain (.inr hi) rfl).frame
  simp only [report,keep _ (by decide : 9999 < 50005),keep _ (by decide : 9999 < 50006),
    keep _ (by decide : 9999 < 50007),keep _ (by decide : 9999 < 50008)]

theorem stat_frame (k : Stat.Kind) (s : St) (r : Reply) :
    Frame s (Stat.out k s r) (Stat.events k s r) := by
  intro i off
  have ne : i ≠ 50008 := by have := off.2.1; omega
  exact ⟨Stat.frame k s r off.1 off.2.2.1 off.2.2.2 ne,
    fun _ he => Stat.before_frame k s r he off.1 off.2.2.1 off.2.2.2 ne⟩

theorem stat_report (k : Stat.Kind) (s : St) (r : Reply) (state : s.regs R.state ≠ 1) :
    report (Stat.out k s r).mem = report s.mem := by
  rw [report,Stat.missing,ite_eq_right (fun h => state h.1)]
  rw [Stat.frame _ _ _ (i := 50005) (by decide) (by decide) (by decide) (by decide),
    Stat.frame _ _ _ (i := 50006) (by decide) (by decide) (by decide) (by decide),
    Stat.frame _ _ _ (i := 50007) (by decide) (by decide) (by decide) (by decide)]
  rfl

def closeArgs (s : St) : St := store (store s 9980 3) 9981 (s.regs R.fd)

def closeOps (fd size : Nat) (r : Reply) : List Action := [.io .close fd size r]

theorem close_rec (s : St) (r : Reply) :
    Records [sys (closeArgs s) r] (closeOps (s.regs R.fd) (s.regs R.size) r) :=
  .single (.io _ _ _ _ _ rfl)

theorem close_frame (s : St) (r : Reply) : Frame s (reply (closeArgs s) r) [sys (closeArgs s) r] := by
  apply plain_frame _ _ (by exact of_decide_eq_true rfl)
  intro i off
  have := off.1
  simp only [closeArgs,store,Isa.upd,ite_eq_right (by omega : i ≠ 9980),ite_eq_right (by omega : i ≠ 9981)]

theorem close_report (s : St) (r : Reply) : report (reply (closeArgs s) r).mem = report s.mem :=
  plain_report _ _ (by exact of_decide_eq_true rfl)

end Clean
end FormLang.Stage2.HostedFile
