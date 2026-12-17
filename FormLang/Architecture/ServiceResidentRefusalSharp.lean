import FormLang.Architecture.ServiceResidentRefusalSplice
import FormLang.Architecture.ServiceResidentRefusalMinimum

namespace FormLang.Architecture.ServiceResidentWitnessElf.Refusal
open Backend.X64
open ServicePilotLiveDecode (bytes)
open ServicePilotWirePoll (Status)
open ServiceResidentWipe
open Sys.KResident (Entry)
open Packet (Code)
variable {origin ram f nonce x e v bank fs}

/-- The minimum successful cost is attained on one status tape. Both
absolute input cursors and the complete earlier histories are retained. -/
theorem immediate (a : Anchor origin x) (s : Transmit.Source ram f nonce x e v bank fs)
    (prior d : Status) (i r : Nat) (out : List UInt8) :
    ∃ st data z, (∀ q, q < i → st q = prior q) ∧ (∀ q, q < r → data q = d q) ∧
      Exchange origin v st data i r out 773 (.ack z) ∧ z.reads = i+52 ∧ z.rx = r+17 := by
  obtain ⟨walk,price⟩ := Transmit.now v i
  obtain ⟨st,t,ops,before,same,tx,cost⟩ := splice s prior _ (fun _ => 1) out walk price
  obtain ⟨good,_,kept,hit,_⟩ := tapes (Echo.source (Transmit.machine t) t.sent) d r
  have poll := shift (Echo.fastest (i := 0) hit) t.reads st same
  obtain ⟨z,rx⟩ := poll.execute (ready (publication a s) s tx)
  have h := Exchange.accepted (origin := origin) tx rx
  rw [cost] at h
  exact ⟨st,good,z,before,fun q l => (kept q l).1,h,rx.reads.trans (by rw [tx.reads,Nat.add_assoc]),rx.rx⟩

private theorem combined {i j k : Nat} (tx : j = i+35000000) (rx : k = j+17000000) :
    k = i+52000000 := by omega

/-- A single status stream, with all 52 bytes ready on their last poll,
attains both maxima. A wrong owner after the same nonce and number
changes the last comparison from a release to the live failure path. -/
theorem sharp (a : Anchor origin x) (s : Transmit.Source ram f nonce x e v bank fs)
    (prior d : Status) (i r : Nat) (out : List UInt8) :
    ∃ st good bad z w, (∀ q, q < i → st q = prior q) ∧
      (∀ q, q < r → good q = d q ∧ bad q = d q) ∧
      Exchange origin v st good i r out 416000384 (.ack z) ∧
      Exchange origin v st bad i r out 416020912 (.post (.scrub w (Done.last w false))) ∧
      z.reads = i+52000000 ∧ w.reads = i+52000000 ∧ z.rx = r+17 ∧ w.rx = r+17 := by
  obtain ⟨walk,price⟩ := delayed v i
  obtain ⟨st,t,ops,before,same,tx,cost⟩ := splice s prior _ Echo.slow out walk price
  obtain ⟨good,bad,kept,hit,pre,err⟩ := tapes (Echo.source (Transmit.machine t) t.sent) d r
  have arm := publication a s
  have start' := ready arm s tx
  obtain ⟨z,yes⟩ := (shift (Echo.slowest hit) t.reads st same).execute start'
  obtain ⟨b,no⟩ := (shift (Echo.wrong pre err) t.reads st same).execute start'
  obtain ⟨w,recov⟩ := ((arm.tx tx.path).rx no).recover st bad b.reads b.rx b.sent
  have ok := Exchange.accepted (origin := origin) tx yes
  have fail := Exchange.refused tx no recov
  rw [cost, show 280000209+136000175 = 416000384 by decide] at ok
  rw [cost, show 280000209+136000169+20534 = 416020912 by decide] at fail
  exact ⟨st,good,bad,z,w,before,kept,ok,fail,combined tx.reads yes.reads,
    combined tx.reads (recov.reads.trans no.reads),yes.rx,recov.rx.trans no.rx⟩

#print axioms immediate
#print axioms sharp

end FormLang.Architecture.ServiceResidentWitnessElf.Refusal
