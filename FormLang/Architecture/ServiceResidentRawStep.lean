import FormLang.Architecture.ServiceResidentRawReject
import FormLang.Architecture.ServiceResidentRawIdle

/-! Service one attempt at the current boundary. The low mask byte is the
only operation that can idle. Truncate both streams at the first failed
operation before considering an invalid-field branch. -/
namespace FormLang.Architecture.ServiceResident.Raw
open Backend.X64 Sys.KResident ServiceResidentWitnessElf
open ServiceResidentWitnessElf.Traffic (Op Walk)
open ServicePilotWirePoll (Status)
open Sys.KReady.Progress (Round)

variable {ram : BootByteWalk.Bytes} {x y v : XSt} {f : Controller.Inputs} {h : Header}
  {input output : Bytes} {bs : List Batch} {rs : List Round} {es pre post : List Entry}
  {s : State} {k : Nat} {b : Batch} {e : Entry} {status : Status} {i j : Nat} {xs : List Op}
variable {raw wire bad : Bytes} {front ops : List Op} {d : Nat → UInt8} {pass : Bool}

open ResidentPoll (Meter)

theorem step (p : Online ram x f h input output bs rs es s y k)
    (status : Status) (d : Nat → UInt8) (i pos : Nat) (bounds : s.count + 16 < 2^64) :
    (∀ n, Traffic.Quiet status false i n) ∨
    (∃ j xs, Follows d pos xs ∧ Lost ram x f h es s y k status i j xs) ∨
    (∃ j, Follows d pos (Abort.drain s) ∧ Meter status i (Abort.drain s) 13 j true (Abort.drain s)) ∨
    ∃ b j, Batch.Valid h s b ∧ Follows d pos (Traffic.turn h s b) ∧
      Meter status i (Traffic.turn h s b) 5165 j true (Traffic.turn h s b) := by
  obtain ⟨ops,rx,kind⟩ := choose p d pos bounds
  cases kind with
  | stop =>
    rcases ResidentPoll.drain s status i with idle | ⟨j,pass,xs,m⟩
    · exact .inl idle.1
    cases pass
    · obtain ⟨ret,site,_,_,bound⟩ := Abort.refused_stop p m.run
      exact .inr (.inl ⟨j,xs,rx.walk m.run,_,13,_,by decide,m,.stop ret site bound⟩)
    · obtain rfl := m.full rfl
      exact .inr (.inr (.inl ⟨j,rx,m⟩))
  | @deny mask fit off =>
    rcases meterMask mask status i with idle | ⟨j,pass,xs,m⟩
    · exact .inl idle.1
    exact .inr (.inl ⟨j,xs,rx.walk m.run,_,_,_,Nat.le_refl _,m,
      .mask fit (mt (subset fit).mp off) (denied p mask xs.length)⟩)
  | over bad =>
    rcases meterWide bad status i with idle | ⟨j,pass,xs,m⟩
    · exact .inl idle.1
    exact .inr (.inl ⟨j,xs,rx.walk m.run,_,_,_,Nat.le_refl _,m,.size bad (over p bad xs.length)⟩)
  | echo ok a len =>
    obtain ⟨_,_,eq,fixed,cap⟩ := (malformed ok a.trace len).2.1
    rcases ResidentPoll.measure eq fixed cap status i with idle | ⟨j,pass,xs,m⟩
    · exact .inl idle.1
    refine .inr (.inl ⟨j,xs,rx.walk m.run,_,_,_,Nat.le_refl _,m,?_⟩)
    cases pass
    · rcases earlier p ok a m.run with loss | cut
      · exact .interrupted ok (.inr ⟨_,_,_,_,_,rfl,a.trace,len⟩) loss
      · exact .duringEcho ok a len cut
    · exact .echo ok a len
  | next ok =>
    rcases ResidentPoll.turn ok status i with idle | ⟨j,pass,xs,m⟩
    · exact .inl idle.1
    cases pass
    · exact .inr (.inl ⟨j,xs,rx.walk m.run,_,_,_,Nat.le_refl _,m,
        .interrupted ok (.inl rfl) (Abort.failed_turn p ok m.run)⟩)
    · obtain rfl := m.full rfl
      exact .inr (.inr (.inr ⟨_,j,ok,rx,m⟩))

#print axioms step
end FormLang.Architecture.ServiceResident.Raw
