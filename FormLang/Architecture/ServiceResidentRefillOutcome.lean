import FormLang.Architecture.ServiceResidentRefillLoad
import FormLang.Architecture.ServiceResidentRefillAbort
import FormLang.Architecture.ServiceResidentRefillClock

namespace FormLang.Architecture.ServiceResidentWitnessElf.Refill
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)
open Packet (Code)
open Sys.KResident (Header Batch Entry)
open Sys.KReady.Progress (Call Round)
open ServicePilotLiveDecode (bytes)
variable {ram : BootByteWalk.Bytes} {origin : XSt} {h : Header}
variable {i count : Nat} {bank : Sys.KService.Bank} {s y v : S}
variable {u w : Status} {b : Batch} {m j k : Nat}
variable {f st d l ops x e a pub fs t n z} {c : Call} {irq : Mask.Supply}
variable {r : Notify.Row ram origin f h.nonce st d l ops x e c [] a pub bank fs t n z}

/-- The nonempty mask is already checked. Every remaining byte has a
bounded poll, so a probe or a certified fault follows on any tape. -/
inductive Outcome (ram : BootByteWalk.Bytes) (origin : XSt) (h : Header)
    (i count : Nat) (bank : Sys.KService.Bank) (s : S) (u w : Status) : Nat → Done.State → Prop where
  | probe {b : Batch} {j : Nat} {y v : S} : Loaded ram origin h i count bank s u w b j y v →
      Outcome ram origin h i count bank s u w (Submit.price b s.reads j) (.active v)
  | abort {k : Nat} {y v : S} : Start ram origin h i count bank s → Submit.Rejected ram origin h u w s k y v →
      Outcome ram origin h i count bank s u w (k+20532) (.scrub v (Done.last v false))

theorem Start.total (p : Start ram origin h i count bank s) (u w : Status) :
    ∃ m t, Outcome ram origin h i count bank s u w m t := by
  rcases Submit.classify h s.bp p.nonempty p.fit p.allow u w s.reads s.rx with
    ⟨j,b,rows⟩ | ⟨j,ps,lane,xs,fault⟩
  · obtain ⟨_,_,path⟩ := p.load rows
    exact ⟨_,_,.probe path⟩
  · obtain ⟨_,_,_,bad,_⟩ := p.abort fault
    exact ⟨_,_,.abort p bad⟩

/-- One clock from a drained publication. A prior refusal or DONE has no
new submission. A new submission has the exact CPU reached at acceptance.
No assumption here that the idle low-byte poll ever receives a wake. -/
inductive Cycle (r : Notify.Row ram origin f h.nonce st d l ops x e c [] a pub bank fs t n z) (u w : Status) (irq : Mask.Supply) : Nat → Phase → Prop where
  | prior {k : Nat} {q : S} {wipe : _} : Renew.Cycle r u w irq k (Notify.post (.scrub q wipe)) →
      Cycle r u w irq k (.prior (Notify.post (.scrub q wipe)))
  | refill {k m : Nat} {s : S} {t : Done.State} : Permit.Accepted r h.enabled u w irq k s →
      Outcome ram origin h e.frame.owner e.number bank s u w m t → Cycle r u w irq (k+m) (.read t)

#print axioms Start.total
#print axioms Outcome
#print axioms Cycle

end FormLang.Architecture.ServiceResidentWitnessElf.Refill
