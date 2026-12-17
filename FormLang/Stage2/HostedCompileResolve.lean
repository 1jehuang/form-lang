import FormLang.Stage2.HostedCompileResolveCopy

/-!
# Each resolution attempt, up to the slot 9 RET

The bytes at the end of the last accepted filename and source are copied
again on every retry. No file is read during the loop. Only the reset and
slot 9 commands are issued, and the reply has not yet been inspected.
-/
namespace FormLang.Stage2.HostedCompile
open SelfHost SelfHost.Stage1 ProofDriver
open LinuxExec.Staging (window)
open LinuxExec (view)
open LinuxSeed (guestWords)
open ProofImports (File Snapshot)
open ProofInbox (cursor records)

variable {files : List File} {xs : List Nat} {a : Nat} {m g : RAM} {s : St}

namespace Resolve
open HostedProof (reply Reset Guest Dispatch guest_reply reply_low)
open Assemble (counter)

variable {i : Nat} {t : St}

def marked (s : St) := Isa.upd s.mem 75 26
def blank (s : St) := reply (marked s) 1 (fun _ => 0)
def selected (s : St) := Isa.upd (blank s) 17301500 524288
def dst (s : St) := setReg (setReg s R.dst (s.regs R.base)) R.dst 19477216
def staged (s : St) (files : List File) := write (selected s) 19477216 (records files)
def returned (s : St) (files : List File) (g : RAM) : St :=
  counter (dst s) (reply (staged s files) 9 g) (s.regs R.free)

theorem selected_low (s : St) (lo : i < 16777216) (off : i ≠ 9999) :
    selected s i = marked s i := by
  rw [selected,Isa.upd,ite_eq_right (by omega),blank,reply_low _ _ _ lo off]

theorem selected_data (h : Input s files) : At (selected s) 400000 (records files) := by
  have last : 400000 + (records files).length < 2497152 := room h.snapshot
  refine At_frame h.data ?_
  intro a lo hi
  rw [selected_low s (by omega) (by omega),marked,Isa.upd,ite_eq_right (by omega)]

private theorem index (t : St) :
    Run B.indexed t B.snapshot (setReg t R.p 400000) [] := Run.assign trivial (Run.label Run.refl)

private def branch : Code :=
  .scalar (.assign R.dst (.bin (.lit 16777216) .add (.lit 2700000))) ::
  .label Label.indexed.bytes :: B.indexed

private theorem branchRun (t : St) :
    Run branch t B.snapshot (setReg (setReg t R.dst (16777216 + 2700000)) R.p 400000) [] := by
  refine Run.assign ⟨trivial,trivial,show 16777216 + 2700000 < 2^64 by decide⟩ (Run.label ?_)
  exact index _

private def choose : Code :=
  .scalar (.assign R.dst (.reg R.base)) ::
  .branch ⟨.reg R.kind, .eq, .lit 5⟩ Label.indexed.bytes ::
  branch

private theorem destination (s : St) (miss : s.regs R.kind ≠ 5) :
    Run choose (serve s (selected s)) B.snapshot (counter (dst s) (selected s) 400000) [] := by
  refine Run.assign trivial (Run.no (decide_eq_false miss) trivial trivial ?_)
  exact branchRun (setReg (serve s (selected s)) R.dst (s.regs R.base))

theorem enter (h : Input s files) :
    Run B.resolve s B.snapshot (counter (dst s) (selected s) 400000)
      [⟨1,Isa.upd (marked s) 9999 1,blank s⟩] := by
  have free : s.regs R.free < s.regs R.bound := by rw [h.free,h.bound]; exact room h.snapshot
  have base : s.regs R.base - 4 = 17301500 := by rw [h.base]
  have large : blank s 12012 = 524288 :=
    (reply_low (marked s) 1 _ (by decide : 12012 < 16777216) (by decide)).trans h.mode
  have miss : s.regs R.kind ≠ 5 := by rw [h.kind]; decide
  refine Run.slot (Run.no (decide_eq_false (Nat.not_le_of_gt free)) trivial trivial (Run.call (blank s) ?_))
  refine Run.store (show s.regs R.base - 4 ≠ 9999 by omega) ⟨trivial,trivial⟩
    ⟨trivial,show 12012 < 33554432 by decide⟩ (show s.regs R.base - 4 < 33554432 by omega) ?_
  change Run choose (serve s (Isa.upd (blank s) (s.regs R.base - 4) (blank s 12012))) _ _ _
  rw [base,large]
  exact destination s miss

theorem request (s : St) (files : List File) : Guest (staged s files) (input files) :=
  ((guest_reply (marked s) 1 (fun _ => 0)).upd 524284 524288).write 2700000 (records files)

theorem invoke (h : Input s files) (g : RAM) :
    ∃ r d, Run B.resolve s B.after_128 (returned s files g) [r,d] ∧ Reset r ∧ Dispatch 9 (input files) g d := by
  have path := copy h.snapshot (dst s) rfl h.free (selected_data h)
  refine ⟨_,_,Run.trans (enter h) (Run.silentThen path ?_),HostedProof.reset _,
    HostedProof.dispatch (request s files) 9 g⟩
  exact Run.call (reply (staged s files) 9 g) Run.refl

theorem guest (s : St) (files : List File) (g : RAM) : Guest (returned s files g).mem g :=
  guest_reply _ _ _

theorem low (s : St) (files : List File) (g : RAM) (hi : i < 16777216) (port : i ≠ 9999) :
    (returned s files g).mem i = marked s i := by
  change reply (staged s files) 9 g i = _
  rw [reply_low _ _ _ hi port,staged,write_out (.inl (by omega)),selected_low s hi port]

theorem regs (s : St) (files : List File) (g : RAM) (r : Fin 23) (p : r ≠ R.p) (dest : r ≠ R.dst) :
    (returned s files g).regs r = s.regs r := by
  simp only [returned,counter,dst,setReg,HostPort.setReg,serve,HostPort.serve,ite_eq_right p,ite_eq_right dest]

end Resolve
end FormLang.Stage2.HostedCompile
