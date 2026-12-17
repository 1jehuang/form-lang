import FormLang.Stage2.LinuxStartRejected
import FormLang.Stage2.HostedDriverErrorBytes

/-! The two early stderr payloads are determined by the compiler error
code. This identifies the event text, not any external terminal behavior. -/
namespace FormLang.Stage2

namespace HostedDriver
open HostedCompile.Resolve (DriverWord)
open Entry (header)

theorem Launch.error_bytes {j : Build} {x s : St} {m : Mem} (start : Launch j x s)
    (frame : ∀ i, DriverWord i → m i = header s i) {id : Nat}
    (sel : (21 ≤ id ∧ id ≤ 32) ∨ id = 64) :
    ProofDriver.read m (m (1000+id)) (m (2000+id)) = errorBytes id := by
  obtain ⟨t,idx,parsed⟩ := start.indexed
  have keep (i : Nat) (region : (1000 ≤ i ∧ i < 3000) ∨ (300000 ≤ i ∧ i < 332768)) :
      m i = t.mem i := by
    rw [frame i (by unfold DriverWord; omega),header,compile_frame _ _ _ (.inr (by omega)) (by omega)]
    exact parsed.frame _ (by omega) (by omega)
  obtain ⟨len,words⟩ := idx.error_bytes sel
  rw [keep (1000+id) (by omega),keep (2000+id) (by omega),len]
  apply ProofDriver.read_eq
  apply SelfHost.Stage1.At_frame words
  intro i low high
  have span := idx.error (id := id) (by omega)
  have lo := span.lo
  have hi := span.hi
  rw [len] at hi
  exact keep i (by omega)

end HostedDriver

namespace LinuxStart
open HostedDriver (Build Transfer errorBytes)

/-- No successful load of the user's source, proof planning or publication
is required. The newline is its own one-byte event. -/
theorem Rejected.diagnostic_bytes {j : Build} {w : HostPort.Window} {prog : Artifact.Bytes}
    {x final : LinuxExec.State} {k : Transfer} {logs : List HostPort.Event}
    (h : Rejected j w prog x final k logs) :
    logs.map HostPort.Log.text = [errorBytes (k.result 75),[10]] := by
  obtain ⟨_,_,_,_,_,_,_,_,early,_⟩ := h.chain
  rw [h.diagnostic,early.launch.error_bytes early.frame (id := k.result 75) early.rejected.code]

end LinuxStart
end FormLang.Stage2
