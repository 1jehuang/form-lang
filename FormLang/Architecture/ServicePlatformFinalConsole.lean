import FormLang.Architecture.ServicePlatformConsole

namespace FormLang.Architecture.ServicePlatformFinalConsole
open Backend.X64 Backend.X64ShippedAccept Backend.X64StagedRun Backend.X64StagedPolicy
open ServicePortLog ServicePlatformUart ServicePlatformQueue ServiceFinish BootSerialReturn

/-- The two executed rows supply the writes. DONE is a modeled suffix,
not a third executed log. -/
def stream (r s : BootSerialReturn.S) := writes r.log ++ writes s.log ++ Receipt.banner true

structure Checked (lsr : Nat → Nat) (B : Nat) (r s : BootSerialReturn.S) (j : Nat) : Prop where
  wire : stream r s = Backend.X64StagedRun.wire
  reads : 119 ≤ j ∧ j ≤ 119*B
  possible : Attempts lsr B 0 [] (stream r s) (some j) (Backend.X64StagedRun.wire.map UInt8.toNat)
  every : ∀ {last out}, Attempts lsr B 0 [] (stream r s) last out →
    last = some j ∧ out = Backend.X64StagedRun.wire.map UInt8.toNat ∧
    ServiceCertificate.released staged 33 (out.map UInt8.ofNat) = some (some 42,some 255)
  cursor : ServicePlatformQueue.cursor lsr B 0 (stream r s) = some j

/-- Transfer the existing console witness without launching another pair.
Its successful attempt already determines the cursor independently of readiness. -/
theorem checked {B lsr j} {r s : BootSerialReturn.S} (p : ServiceRun.Pair staged B lsr)
    (w : Within B lsr) (c : ServicePlatformConsole.Console p j)
    (a : writes r.log = writes p.a.t.log) (b : writes s.log = writes p.d.t.log) :
    Checked lsr B r s j := by
  have _ready := w
  have eq : stream r s = ServicePlatformConsole.stream p := by rw [stream,a,b]; rfl
  refine ⟨eq.trans (paired admission staged_exit p),c.reads,?_,?_,?_⟩
  · rw [eq]; exact c.possible
  · intro last out runs
    rw [eq] at runs
    exact c.every runs
  · rw [eq]; exact (exact_cursor c.possible).1

#print axioms checked

end FormLang.Architecture.ServicePlatformFinalConsole
