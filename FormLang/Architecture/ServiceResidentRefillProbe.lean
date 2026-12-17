import FormLang.Architecture.ServiceResidentRefillObserved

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
variable {ph : Phase} {ie : Bool}

theorem probe (r : Notify.Row ram origin f h.nonce st d l ops x e c [] a pub bank fs t n z)
    (lit : Renew.Literal x.m.mem) (permit : Permit.Has h.enabled x e)
    (ie : Bool) (pc : v.pc = 0x11ec40) :
    drive origin ie u w irq m (latch (Notify.beginAt pub a.first (Echo.cursor a) a.out)) = some (.read (.active v)) ↔
      ∃ k s b j y, m = k+Submit.price b s.reads j ∧
      Permit.Accepted r h.enabled u w irq k s ∧
      Loaded ram origin h e.frame.owner e.number bank s u w b j y v := by
  have obs := observed (h := h) (u := u) (w := w) (irq := irq) (m := m)
    (ph := .read (.active v)) r lit permit ie
  constructor
  · intro run
    cases obs.mpr ⟨run,pc⟩ with
    | refill accepted out =>
      cases out with
      | probe loaded => exact ⟨_,_,_,_,_,rfl,accepted,loaded⟩
  · rintro ⟨k,s,b,j,y,eq,accepted,loaded⟩
    subst m
    exact (obs.mp (.refill accepted (.probe loaded))).1

#print axioms probe

end FormLang.Architecture.ServiceResidentWitnessElf.Refill
