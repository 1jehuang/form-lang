import Lean
import FormLang.Machine.Platform
import FormLang.Machine.LiveImage
import FormLang.Machine.ExecProof
import FormLang.Machine.NaturalTrace
import FormLang.Machine.ObjectProgress
import FormLang.Machine.RVProgress
import FormLang.Machine.Generated
import FormLang.Machine.ObjectGenerated
import FormLang.Machine.ArenaGenerated

/-! Audit the generated-code and supervisor proofs separately. The RV64
backend imports a different compiler closure; it must not change the
independent resident-model import boundary. NativeAudit additionally checks
the complete source inventory and the host compiler. -/
open Lean in
run_meta do
  let env ← getEnv
  let mut modules : Nat := 0
  let mut decls : Nat := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`FormLang.Machine).isPrefixOf mod then
      modules := modules + 1
      for root in data.constNames do
        decls := decls + 1
        for ax in ← collectAxioms root do
          unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
            throwError m!"unexpected axiom {ax} in {root} from {mod}"
  unless decls > 0 do throwError "empty machine proof audit"
  logInfo m!"Machine: audited {decls} declarations across {modules} source modules"

-- The proof-carrying compiler supplies its own byte and layout premises.
open FormLang in
example {fs tr bs} (ok : Stage2.ProofGate.verifyAny fs tr bs = true) :
    ∃ cells, Machine.Generated.Executes fs tr bs cells := Machine.Generated.issued ok

-- Prevent a new target-success or execution-trace premise at the gate.
open FormLang.Machine in
example {i f k} (ok : Kernel.admit i f = .ok k) (w : EndToEnd.World) (n : Nat) :
    FullImage.Through f k w (Preflight.first f k (SourceClock.sampled f k w) n).index :=
  ((FullImage.verified ok).bounded w n).2.2

open FormLang.Machine in
example {i f k} (ok : Kernel.admit i f = .ok k) (w : EndToEnd.World)
    (safe : FullImage.Safe f k w) (n : Nat) : FullImage.Through f k w n :=
  (FullImage.verified ok).running w safe n

open FormLang.Machine in
example {i f k} (ok : Kernel.admit i f = .ok k) (reset : EndToEnd.World)
    (users : VirtualDelivery.Responses) (n : Nat) :
    let w := VirtualDelivery.world reset users
    let s := EndToEnd.spec f k (SourceClock.sampled f k w)
    (∀ j < n, Access.Data k (s j)) → (∀ j < n, Platform.Ranges k (s j)) →
      FullImage.Through f k w n :=
  Platform.execution ok reset users n

-- A hook that assumes a correct stack, saved chain or successful machine
-- execution here would not have this signature.
open FormLang.Machine in
example {i f k} (ok : Kernel.admit i f = .ok k) (reset : EndToEnd.World)
    (users : VirtualDelivery.Responses) (n : Nat) :
    let w := VirtualDelivery.world reset users
    let s := EndToEnd.spec f k (SourceClock.sampled f k w)
    (∀ j < n, RankCheck.check f k (s j) = none) → LiveImage.Through f k w n :=
  LiveImage.checked ok reset users n
