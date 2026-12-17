import FormLang.Architecture.ServiceResidentRefusalLive

namespace FormLang.Architecture.ServiceResidentWitnessElf.Refusal
open Backend.X64
open ServicePilotLiveDecode (bytes)
open ServicePilotWirePoll (Status)
open ServiceResidentWipe
open Sys.KResident (Entry)
open Packet (Code)
open ServicePilotSerial (transfer)

section
variable {st u : Status} {a : Nat} (same : ∀ q, u (a+q) = st q)
include same

private theorem rxShift (i fuel : Nat) :
    transfer u false (a+i) fuel = Prod.map (a+·) id (transfer st false i fuel) := by
  induction fuel generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [transfer, transfer, same, Nat.add_assoc]
    simp only [Bool.false_eq_true, ↓reduceIte]
    split <;> first | rfl | split <;> first | rfl | exact ih _

private theorem pollShift {i j b ok} (p : Traffic.Poll st i (.rx b) j ok) :
    Traffic.Poll u (a+i) (.rx b) (a+j) ok := by
  change transfer st false i (Traffic.uart false).limit = (j,ok) at p
  change transfer u false (a+i) (Traffic.uart false).limit = (a+j,ok)
  rw [rxShift same, p]
  rfl

private theorem priceShift {i j b ok} (p : Traffic.Poll st i (.rx b) j ok) (w : Echo.Reader) :
    w.poll u (a+i) (a+j) ok = w.poll st i j ok := by
  have lo := (Echo.span_bound p).1
  have last : a+j-1 = a+(j-1) := by omega
  cases w <;> simp [Echo.Reader.poll, Transmit.pulse, Echo.span, Echo.delay, last, same, Nat.add_assoc, show a+j-(a+i) = j-i by omega]

private theorem chargeShift {w i xs j ok bs n} (p : Echo.Charge w st i xs j ok bs n) :
    Echo.Charge w u (a+i) xs (a+j) ok bs n := by
  induction p with
  | done => exact .done _
  | stop h => rw [← priceShift same h w]; exact .stop (pollShift same h)
  | move h _ ih => rw [← priceShift same h w]; exact .move (pollShift same h) ih
end

theorem shift {st d c ws i r j l pass n} (p : Echo.Plan st d c ws i r j l pass n)
    (a : Nat) (u : Status) (same : ∀ q, u (a+q) = st q) :
    Echo.Plan u d c ws (a+i) r (a+j) l pass n := by
  induction p with
  | done => exact .done _ _
  | stop h bad => exact .stop (chargeShift same h) bad
  | move h _ ih => exact .move (chargeShift same h) ih

#print axioms shift
end FormLang.Architecture.ServiceResidentWitnessElf.Refusal
