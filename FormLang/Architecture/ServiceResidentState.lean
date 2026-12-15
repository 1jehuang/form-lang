import FormLang.Architecture.ServiceResidentBootBank
import FormLang.Architecture.ServiceResidentIntake
import FormLang.Architecture.ServiceResidentRingEnter

namespace FormLang.Architecture.ServiceResidentWitnessElf.Controller
open Backend.X64 Sys.KResident

structure Live (ram : BootByteWalk.Bytes) (nonce n : Nat) (s : Sys.KService.Bank)
    (fs : List Sys.KServiceSession.Frame) (x : XSt) : Prop where
  sp : x.r RSP = 0x11af90
  ready : ServiceResidentStage.Ready x
  held : Admission.Holds s x
  pending : Intake.Pending x fs
  seq : x.m.mem 0x11b400 = n
  boot : x.m.mem 0x11b408 = nonce
  text : ServicePilotLiveDecode.Text (ServicePilotLoadedRun.load resident ram) x

theorem Live.transport {ram nonce n s fs x y} (l : Live ram nonce n s fs x)
    (keep : Scheduler.Frame x y) : Live ram nonce n s fs y := by
  refine ⟨keep.sp.trans l.sp, l.ready.transport keep.sp ?_, l.held.transport ?_,
    l.pending.transport ?_, (keep.keep _ (by unfold Scheduler.GP; decide) (by unfold Scheduler.Private; decide)).trans l.seq,
    (keep.keep _ (by unfold Scheduler.GP; decide) (by unfold Scheduler.Private; decide)).trans l.boot, ?_⟩
  · intro a hi
    exact keep.keep a (by unfold Scheduler.GP; omega) (by unfold Scheduler.Private; omega)
  · intro a lo hi
    exact keep.keep a (by unfold Scheduler.GP; omega) (by unfold Scheduler.Private; omega)
  · intro a lo hi
    exact keep.keep a (by unfold Scheduler.GP; omega) (by unfold Scheduler.Private; omega)
  · intro a lo hi
    exact (keep.keep a (by unfold Scheduler.GP; omega)
      (by unfold Scheduler.Private; omega)).trans (l.text a lo hi)

def start (ram : BootByteWalk.Bytes) (x : XSt) (h : Header) :=
  Scheduler.install (BootBank.start ram x h)

theorem boot {h : Header} (valid : h.Valid) (ram : BootByteWalk.Bytes) (x : XSt) :
    Live ram h.nonce 0 (bank h.accounts) [] (start ram x h) ∧
    Scheduler.Table (start ram x h) (Sys.Kernel.rec 15) 0 ∧
    ServicePilotRecurring.counter (start ram x h) = 0 := by
  have e := BootBank.boot valid ram x
  have l : Live ram h.nonce 0 (bank h.accounts) [] (BootBank.start ram x h) :=
    ⟨e.sp, e.ready, e.held, ⟨by simp, by simp, fun i hi _ => e.slots i hi⟩,
      e.sequence, e.nonce, e.text⟩
  exact ⟨l.transport ⟨congrFun (Scheduler.install_regs _) RSP,
    fun a ha _ => Scheduler.install_frame _ a ha⟩, Scheduler.installed _,
    (Scheduler.install_frame _ 0x117018 (by unfold Scheduler.GP; decide)).trans e.count⟩

def intake (x : XSt) (b : Batch) := Scheduler.activate (Intake.receive x b) b.mask

theorem load {ram h s b x} (ok : Batch.Valid h s b) (hi : s.cursor < 16)
    (l : Live ram h.nonce s.count (bank s.accounts) [] x)
    (t : Scheduler.Table x (Sys.Kernel.rec s.cursor) 0) :
    Live ram h.nonce s.count (bank s.accounts) ((play s b).entries.map Entry.frame) (intake x b) ∧
    Scheduler.Active (intake x b) (Sys.Kernel.rec s.cursor) b.mask ∧
    ServicePilotRecurring.counter (intake x b) = ServicePilotRecurring.counter x := by
  obtain ⟨rows, regs, mem⟩ := Intake.load ok hi l.pending
  have act := Scheduler.activate_frame (Intake.receive x b) b.mask
  refine ⟨Live.transport ?_ act, Scheduler.activate_table (t.transport ?_) ok.maskFits,
    (act.keep 0x117018 (by unfold Scheduler.GP; decide)
      (by unfold Scheduler.Private; decide)).trans (mem _ (by decide))⟩
  · exact ⟨(regs RSP).trans l.sp, l.ready.transport (regs RSP) (fun a ha => mem a (by omega)),
      l.held.transport (fun a _ ha => mem a (by omega)), rows,
      (mem _ (by decide)).trans l.seq, (mem _ (by decide)).trans l.boot,
      fun a lo hi => (mem a (by omega)).trans (l.text a lo hi)⟩
  · intro a ha
    unfold Scheduler.GP at ha
    exact mem a (by omega)

#print axioms Live.transport
#print axioms boot
#print axioms load
end FormLang.Architecture.ServiceResidentWitnessElf.Controller
