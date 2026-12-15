import FormLang.Architecture.ServiceResidentRawUnique
import FormLang.Architecture.ServiceResidentRawAccepted

/-! A single projected boot is enough for every finite, count-safe command
horizon. The receiver supplies arbitrary bytes and the line status may stall
forever. This is not an instruction trace of the entire C controller, a
liveness guarantee, or evidence that physical devices obey the model. -/
namespace FormLang.Architecture.ServiceResident.Raw
open Backend.X64 Sys.KResident ServiceResidentWitnessElf
open ServiceResidentWitnessElf.Traffic (Op Walk)
open ServicePilotWirePoll (Status)
open Sys.KReady.Progress (Round)

variable {ram : BootByteWalk.Bytes} {x y v : XSt} {f : Controller.Inputs} {h : Header}
  {input output : Bytes} {bs : List Batch} {rs : List Round} {es pre post : List Entry}
  {s : State} {k : Nat} {b : Batch} {e : Entry} {status : Status} {i j : Nat} {xs : List Op}
variable {raw wire bad : Bytes} {front ops : List Op} {d : Nat → UInt8} {pass : Bool}

/-- Existence and observable uniqueness. The controller inputs and the
initial machine may differ in the uniqueness clause. This says nothing
about equality of hidden or unsampled machine state. -/
theorem execute (ram : BootByteWalk.Bytes) (initial : XSt) (plan : ServicePilotProbeBoot.Plan) :
    ∃ x, Startup.Run ram initial plan x ∧ Guards (Traffic.read resident) ∧
      ∀ f status d (limit : Nat), 16*limit < 2^64 →
        ∃ j xs tag, Receipt ram x f status d limit j xs tag ∧ Samples status limit j xs tag ∧
          ∀ {other y g k ys q}, Receipt other y g status d limit k ys q →
            j = k ∧ xs = ys ∧ tag = q := by
  obtain ⟨x,boot⟩ := Startup.boot ram initial plan
  refine ⟨x,boot,guards,?_⟩
  intro f status d limit fits
  obtain ⟨j,xs,tag,r⟩ := run boot.armed f status d limit fits
  exact ⟨j,xs,tag,r,r.result.timed,fun other => r.unique other⟩

#print axioms execute
end FormLang.Architecture.ServiceResident.Raw
