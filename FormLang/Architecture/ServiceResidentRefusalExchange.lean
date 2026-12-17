import FormLang.Architecture.ServiceResidentRefusalRun
import FormLang.Architecture.ServiceResidentRefusalReturn
import FormLang.Architecture.ServiceResidentRefusalSource
import FormLang.Architecture.ServiceResidentRefusalTX
import FormLang.Architecture.ServiceResidentRefusalRX

namespace FormLang.Architecture.ServiceResidentWitnessElf.Refusal
open Backend.X64
open ServicePilotLiveDecode (bytes)
open ServicePilotWirePoll (Status)
open ServiceResidentWipe
open Sys.KResident (Entry)
open Packet (Code)
/-- The three disjoint endings of one response. A failed transaction pays
for its own eleven return instructions and its own cleanup, with no
second request, reset or charge for crossing a projection boundary. -/
inductive Exchange (origin v : XSt) (st d : Status) (i r : Nat) (out : List UInt8) :
    Nat → State → Prop where
  | short {j ops u w} :
      Transmit.Outcome v st i out j false ops u →
      Recovery origin (Transmit.machine u) st d u.reads r u.sent w →
      Exchange origin v st d i r out (Transmit.bill st i j false ops.length + 20534)
        (.post (.scrub w (Done.last w false)))
  | refused {j ops u l p n z w} :
      Transmit.Outcome v st i out j true ops u →
      Echo.Outcome (Transmit.machine u) st d u.reads r u.sent l p false n z →
      Recovery origin (Echo.machine z) st d z.reads z.rx z.sent w →
      Exchange origin v st d i r out (Transmit.bill st i j true ops.length + n + 20534)
        (.post (.scrub w (Done.last w false)))
  | accepted {j ops u l p n z} :
      Transmit.Outcome v st i out j true ops u →
      Echo.Outcome (Transmit.machine u) st d u.reads r u.sent l p true n z →
      Exchange origin v st d i r out (Transmit.bill st i j true ops.length + n) (.ack z)

variable {origin ram f nonce x e v bank fs}

theorem ready {st i out j ok ops u} (a : Armed origin v)
    (s : Transmit.Source ram f nonce x e v bank fs) (tx : Transmit.Outcome v st i out j ok ops u) :
    Echo.Ready (Echo.source (Transmit.machine u) u.sent) := by
  obtain ⟨_,_,_,ports,owner,_⟩ := s.preserves tx.path
  have h := a.tx tx.path
  have small : (Transmit.machine u).r 5 < 16 := by rw [owner, ← s.owner]; exact s.small
  exact ⟨Echo.attached h.code, h.sp, small, ports.2⟩

/-- All status and data tapes, including silence, starting at this issued
publication and these absolute cursors. No successful walk is required. -/
theorem exchange (a : Anchor origin x) (s : Transmit.Source ram f nonce x e v bank fs)
    (st d : Status) (i r : Nat) (out : List UInt8) :
    ∃ n z, Exchange origin v st d i r out n z := by
  have live := publication a s
  obtain ⟨j,ok,ops,u,tx⟩ := s.total st i out
  cases ok with
  | false =>
    obtain ⟨w,end'⟩ := (live.tx tx.path).recover st d u.reads r u.sent
    exact ⟨_,_,.short tx end'⟩
  | true =>
    obtain ⟨l,p,pass,k,z,rx,_⟩ := Echo.classify _ st d u.reads r _ (ready live s tx)
    cases pass with
    | false =>
      obtain ⟨w,end'⟩ := ((live.tx tx.path).rx rx).recover st d z.reads z.rx z.sent
      exact ⟨_,_,.refused tx rx end'⟩
    | true => exact ⟨_,_,.accepted tx rx⟩

#print axioms Exchange
#print axioms ready
#print axioms exchange

end FormLang.Architecture.ServiceResidentWitnessElf.Refusal
