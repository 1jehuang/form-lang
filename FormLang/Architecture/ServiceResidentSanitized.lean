import FormLang.Architecture.ServiceResidentOnline

namespace FormLang.Architecture.ServiceResidentWitnessElf.Controller
open Backend.X64 Sys.KResident
open Scrub.Low (byte)

def CleanStage (x : XSt) := ∀ a, 0x11b900 ≤ a → a < 0x11c100 → byte x a = 0

private theorem CleanStage.keep {x y : XSt} (st : CleanStage x)
    (mem : ∀ a, 0x11b900 ≤ a → a < 0x11c100 → y.m.mem a = x.m.mem a) : CleanStage y := by
  intro a lo hi
  rw [← st a lo hi, byte, byte, mem _ (by unfold cell; omega) (by unfold cell; omega)]

theorem clean_start {ram x h} (v : Header.Valid h) (a : Startup.Armed ram x) :
    CleanStage (start x h) := by
  have st : CleanStage x := by
    intro p lo hi
    have zero : x.m.mem (cell p) = 0 :=
      (a.high _ (by unfold cell; omega)).trans
        (ServiceResidentImage.bss resident_image ram _ 8 (by unfold cell; omega) (by unfold cell; omega))
    rw [byte, zero]
    simp [Isa.getB]
  have e := BootBank.boot v a
  apply st.keep
  intro p lo hi
  unfold start
  rw [Scheduler.install_frame _ p (by unfold Scheduler.GP; omega),
    Prologue.frame e.sp p (by omega), e.frame p (by omega) (by omega)]

theorem CleanStage.transport {x y} (s : CleanStage x) (eq : Scheduler.Frame x y) :
    CleanStage y :=
  s.keep fun a lo hi => eq.keep a (by unfold Scheduler.GP; omega) (by unfold Scheduler.Private; omega)

theorem CleanStage.intake {ram h s b x} (st : CleanStage x) (ok : Batch.Valid h s b)
    (hi : s.cursor < 16) (l : Live ram h.nonce s.count (bank s.accounts) [] x) :
    CleanStage (Controller.intake x b) := by
  have mem := (Intake.load ok hi l.pending).2.2
  exact (st.keep (y := Intake.receive x b) fun a _ ha => mem a (.inl ha)).transport
    (Scheduler.activate_frame _ _)

/-- Controller memory at publication, before advancing the scheduler. -/
structure Sanitized (ram : BootByteWalk.Bytes) (e : Entry) (fs : List Sys.KServiceSession.Frame)
    (v : XSt) : Prop where
  stage : CleanStage v
  fresh : Preemption.Fresh ram v
  pending : Intake.Pending v fs
  slot : ∀ d, d < 271 → byte v (Admission.start e.frame.owner + d) = 0

theorem Delivery.sanitized {ram f nonce n s t fs x e y k}
    (d : Delivery ram f nonce n s t fs x e y k) (st : CleanStage x) :
    Sanitized ram e fs (publish y e.frame.owner) := by
  have owner := (d.before.pending.rows e.frame (.head _)).owner
  have stage : CleanStage y := by
    cases job : ServiceResidentCalls.work e with
    | some q => exact (d.paid job).2.2.1
    | none =>
      rw [(d.skipped job).1]
      exact st.keep fun a lo _ => Admission.frame x owner a (.inr lo)
  have pending : Intake.Pending y (e.frame :: fs) :=
    d.before.pending.transport fun a lo _ => d.post.slots a lo
  have mem (a : Nat) (ne : a ≠ 0x11b400) (away : a < 0x11c100 ∨ 0x11d1f0 ≤ a) :=
    (d.output.frame a ne).trans (d.clearSlot.keep.frame a away)
  unfold publish
  refine ⟨stage.keep (fun a lo hi => mem a (by omega) (.inl hi)),
    (d.path.fresh owner d.before.fresh).transport (fun a ha => mem a (by omega) (by omega)),
    pending.pop.transport (fun a lo _ => d.output.frame a (by omega)), ?_⟩
  intro i hi
  rw [byte, d.output.frame _ (by unfold cell Admission.start; omega)]
  exact d.clearSlot.zero i hi

#print axioms clean_start
#print axioms CleanStage.transport
#print axioms CleanStage.intake
#print axioms Delivery.sanitized
end FormLang.Architecture.ServiceResidentWitnessElf.Controller
