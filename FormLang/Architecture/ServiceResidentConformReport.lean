import FormLang.Architecture.ServiceResidentConformActive
import FormLang.Architecture.ServiceResidentConformAuthorization
import FormLang.Architecture.ServiceResidentConformRetire

namespace FormLang.Architecture.ServiceResidentWitnessElf.Conform
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S machine)
open Sys.KResident (Header Batch Entry)
open Circulate (Row End invoice)
open Roundtrip (Port Turn Session Safe Final Leg Result)
open ServiceResidentBus (Pulse ticks)
open Bootstrap (Source log Endpoint Released)
open ServiceResidentWipe
open Sys.KResident (Dialogue play readBatch readBatch_iff readHeader readHeader_iff bank)
open Sys.KServiceSession (Frame)
open Sys.KService (Bank)
variable {ram : BootByteWalk.Bytes} {cpu x : XSt} {plan : ServicePilotProbeBoot.Plan}
variable {ie : Bool} {st d : Status} {irq : Mask.Supply} {q : List Pulse}
variable {h : Header} {b : Batch} {s y v : S} {j n : Nat}
variable {f : Controller.Inputs} {rows : List Row} {out : End}
variable {xs : List Leg} {dst : Result}
variable {p r : Port} {k m : Nat} {t : S} {z : Scrub.S}
variable {u w : Sys.KResident.State} {input output : List UInt8} {bs : List Batch} {es : List Entry}
open ServiceResident.Grant
open Sys.KResident (History owned)
open Sys.KResident.Review (Book view Exchange)
open Sys.KServiceRecovery (Job price)
variable {old fresh : Book} {visits : List Exchange} {g : Header}
variable {tape : Sys.KResident.Stream.Trace} {actual : List Entry}

/-- The stream prediction is independent of the resident run. At a live
NEXT the forecast can include later payments. The complete balance is
read from the return state, not from the wiped RAM. -/
structure Report (ram : BootByteWalk.Bytes) (x : XSt) (h : Header)
    (f : Controller.Inputs) (st d : Status) (old : Book) (visits : List Exchange)
    (w : Sys.KResident.State) (fresh : Book) (bs : List Batch)
    (tape : Sys.KResident.Stream.Trace) (actual : List Entry) (dst : Result) : Prop where
  evidence : Receipt h old visits w fresh bs tape d actual dst
  each : ∀ {i e}, actual[i]? = some e →
    ∃ row job, Authorized ram x h f st d old fresh bs actual i e row job
  current : ∀ {p}, dst = .next p → ∀ i, i < 16 →
    let a := Admission.account Admission.bankLayout p.cpu i
    a.fuel + ((owned i actual).map Entry.charge).sum = (view old i).account.fuel ∧
    a.epoch = (view old i).account.epoch + (owned i actual).length ∧
    a.epoch ≤ (view fresh i).account.epoch ∧ (view fresh i).account.fuel ≤ a.fuel
  stopped : ∀ {t z}, dst = .exit true t z →
    ServiceResident.Raw.window d 0 t.rx = tape.input ∧ actual = tape.entries ∧
    t.sent = tape.output ∧ w.count = actual.length ∧
    ∀ i, i < 16 → Admission.account Admission.bankLayout (machine t) i = (view fresh i).account
  wiped : ∀ {ok t z}, dst = .exit ok t z → Roundtrip.Erased ok t z

theorem report (r : Bootstrap.Run ram x ie st d irq q v h b s j y f rows out xs dst)
    (proof : Verified g old visits w fresh bs tape)
    (test : overlap d 0 (rx dst) tape.input = true) :
    g = h ∧ Report ram x h f st d old visits w fresh bs tape (log rows xs) dst := by
  obtain ⟨same, cert⟩ := receipt r proof test
  refine ⟨same, cert, fun hit => authorized r cert hit, ?_, ?_, ?_⟩
  · intro p next i hi
    exact ⟨live_balance r cert next i hi, live r cert next i hi⟩
  · intro t z yes
    obtain ⟨received, entries, sent⟩ := cert.success yes
    exact ⟨received, entries, sent, retirement r cert yes⟩
  · intro ok t z fin
    subst dst
    exact r.safe

/-- Offering a checked plan never constrains bytes after its end. -/
theorem offered_ok (input : List UInt8) (tail : Nat → UInt8) (limit : Nat) :
    overlap (offered input tail) 0 limit input = true := by
  apply overlap_iff.mpr
  intro k hk _
  simp [offered, List.getElem?_eq_getElem hk]

#print axioms Report
#print axioms report
#print axioms offered_ok

end FormLang.Architecture.ServiceResidentWitnessElf.Conform
