import FormLang.Architecture.ServiceRun
import FormLang.Architecture.ServiceStart

/-! B's saved yield frame survives A's whole service lane. The IRET consumes
post-dispatch RAM, which also backs the resumed guest projection. -/
namespace FormLang.Architecture.ServicePeerRestore
open Backend.X64 Guest BootPair BootInterrupt ServiceExitGate ServiceRun
open ServiceHandoff (jobId)
open BootRestore (Retained view)
open ServiceStart (Initial afterInt)
open Sys.X86Trap (St cpl)

variable {b : ByteArray} {uart : Receipt.Bytes} {B : Nat} {lsr : Nat → Nat}

private theorem install_high (s : XSt) (t : Trap) (p : Nat) (high : frame true ≤ p) :
    (install s false t).m.mem p = s.m.mem p := by
  have ne (q : Nat) (h : q < frame true) : p ≠ q := Nat.ne_of_gt (Nat.lt_of_lt_of_le h high)
  simp only [install, ite_eq_right (ne current (by decide)),
    ite_eq_right (ne (frame false+120) (by decide)),
    ite_eq_right (ne (frame false+120+8) (by decide)),
    ite_eq_right (ne (frame false+120+16) (by decide)),
    ite_eq_right (ne (frame false+120+24) (by decide)),
    ite_eq_right (ne (frame false+120+32) (by decide)),
    ite_eq_right (ne (frame false+120+40) (by decide)),
    ite_eq_right (ne (frame false+120+48) (by decide))]

private theorem interrupt (ok : ServiceCapstone.check b = some uart) (a : Lane b false B lsr) :
    Retained true a.guest.x a.irq := by
  obtain ⟨valid,shim,_⟩ := ServicePolicy.admission_iff.mp (ServiceCapstone.accepted ok).1
  have cert := (ServiceCertificate.gate valid).1
  let e := a.guest
  let s := supervisor e.kernel (Exit.publish (exec1 .ret e.z))
  let u := BootTSS.setStack (BootTSS.planned b false) e.user
  have hit := BootIDT.delivers cert .exit s false u e.gf
  rw [BootGate.run_correct cert (show u.cs = 0x23 from e.cs)
    (BootTSS.stack cert (BootTSS.selected cert false) e.user).1] at hit
  have eq := Option.some.inj (e.entered.symm.trans hit)
  intro k _
  have sep : token false ≤ frame true := by decide
  have guest := BootSecondEntry.above_stack valid shim e.start e.shim e.path
    (frame true+8*k) (by omega)
  refine Eq.trans (b := s.m.mem (frame true+8*k)) ?_ guest
  rw [eq]; exact install_high _ _ _ (Nat.le_add_right _ _)

/-- Only the twenty words read by POP and IRET need to cross the lane. -/
theorem retained (ok : ServiceCapstone.check b = some uart) (a : Lane b false B lsr) :
    Retained true a.guest.x a.out := by
  have dispatch := BootRestore.dispatch_retains
    (ServiceDispatch.ready a.incoming a.ready a.effect) a.branch.run true
  have sep : frame false + 120 ≤ frame true ∧
      Scrub.Low.stack (BootTSS.tenant false) ≤ frame true ∧
      8*(Scrub.Low.first (BootTSS.tenant false)+1024) ≤ frame true := by decide
  intro k hk
  let p := frame true+8*k
  have serial := a.ready.rest p (.inr (by unfold p; omega))
  have reset := a.effect.frame p (.inr (by unfold p; omega))
    (by intro j hj; unfold p; omega)
  exact (dispatch k hk).trans (reset.trans (serial.trans (interrupt ok a k hk)))

private theorem inherit_ram {x : XSt} {v : St} (same : Shim.resume x v = x) (m : Nat → Nat) :
    Shim.resume {x with m := {x.m with mem := m}} v = {x with m := {x.m with mem := m}} :=
  congrArg (fun y : XSt => {y with m := {y.m with mem := m}}) same

/-- Return from B's actual yield, projecting the restored registers onto the
warm B state with all of A's post-dispatch memory, not the initial image. -/
theorem resume {u s gf x} (ok : ServiceCapstone.check b = some uart) (a : Lane b false B lsr)
    (h : Initial true u) (invoke : BootIDT.invoke b 128 true s true
      (BootTSS.setStack (BootTSS.planned b true) (afterInt u)) gf = some x)
    (entry : Incoming x true) (hold : Retained true (save x) a.guest.x)
    (ready : BootSecondEntry.Ready b a.out.m.mem) (scratch : St) :
    ∃ v, BootRestore.execute b (view a.out true scratch) = some v ∧ v.rip = 0x200002 ∧
      cpl v = 3 ∧ Shim.resume (BootSecondEntry.user b a.out.m.mem) v = BootSecondEntry.user b a.out.m.mem ∧
      Call.Start b (jobId true) (Shim.resume (BootSecondEntry.user b a.out.m.mem) v) := by
  have cert := (ServiceCertificate.gate (ServicePolicy.admission_iff.mp (ServiceCapstone.accepted ok).1).1).1
  have kept : Retained true (save x) a.out := fun k hk => (retained ok a k hk).trans (hold k hk)
  obtain ⟨v,run,ip,user,same,_⟩ := ServiceStart.afterYield cert h invoke entry kept scratch
  have eq : Shim.resume (BootSecondEntry.user b a.out.m.mem) v = BootSecondEntry.user b a.out.m.mem :=
    inherit_ram same _
  exact ⟨v,run,ip,user,eq,by rw [eq]; exact BootSecondEntry.start ready⟩

end FormLang.Architecture.ServicePeerRestore
