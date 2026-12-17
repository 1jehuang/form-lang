import FormLang.Stage2.HostedCompileSimdFrame
import FormLang.Stage2.HostedCompilePacket

/-! The service writes its status in the gap between the control words and
the root. Do not require the whole interval between these spans to survive. -/
namespace FormLang.Stage2.HostedCompile.Simd
open SelfHost.Stage1 ProofGate ProofDriver

variable {files : Files} {p : ProofSource.Plan} {s : St} {m : RAM}

theorem scalar_pending (src : From true files p) (pend : Pending p s.mem) :
    Pending p (scalar s).mem :=
  pend.keep src (fun i _ _ => scalar_frame s i (by omega))

theorem request_pending (src : From true files p) (pend : Pending p s.mem) :
    Pending p (request s) :=
  pend.keep src (fun i _ _ => request_low s i (by omega) (by omega))

/-- The two needed service frame intervals exclude all three return cells. -/
theorem installed_pending (src : From true files p) (pend : Pending p s.mem)
    (controls : ∀ i, 12000 ≤ i → i < 12014 → m i = request s i)
    (slices : ∀ i, 800000 ≤ i → i < 2100000 → m i = request s i) :
    Pending p (installed s m).mem := by
  have req := request_pending src pend
  have size := (Jobs.bounds src).program
  have total := wire_bound src
  have low (i : Nat) (a : 12000 ≤ i) (b : i < 12014) : (installed s m).mem i = request s i :=
    (installed_low _ _ _ (by omega)).trans (controls i a b)
  have data (i : Nat) (a : 800000 ≤ i) (b : i < 2100000) : (installed s m).mem i = request s i :=
    (installed_low _ _ _ (by omega)).trans (slices i a b)
  refine ⟨At_frame req.program (fun i a b => data i a (by omega)),
    At_frame req.jobs (fun i a b => data i (by omega) (by omega)),?_,?_,?_,?_,?_⟩
  all_goals rw [low _ (by decide) (by decide)]
  · exact req.start
  · exact req.stop
  · exact req.count
  · exact req.mode
  · exact req.len

end FormLang.Stage2.HostedCompile.Simd
