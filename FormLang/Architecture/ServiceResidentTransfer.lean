import FormLang.Architecture.ServiceResidentTransferCuts

namespace FormLang.Architecture.ServiceResidentWitnessElf.Transfer
open Backend.X64 Sys.KService
open ServiceResidentStage (Op Addr Trace Paid Handoff Ready Copied sites cost copyCost)
open Gate (S)
open Packet (data Code)
open BootByteWalk (Bytes)
open Sys.KResident (Entry)

/-- A receipt for exactly this occurrence, not a lookup by owner. Preserve
the live service witness and post-return sanitization from the same run. -/
def Hit (ram : Bytes) (f : Controller.Inputs) (nonce : Nat) (x : XSt) (e : Entry) : Prop :=
  ∃ n s t fs z y w b j dst, Issue.Settled ram f nonce n s t fs x e y w b j ∧
    Receipt ram (f n) x e z y w b j dst ∧
    Controller.Sanitized ram e fs (Controller.publish b e.frame.owner) ∧
    j = ServiceResident.billed e

theorem hit {ram f nonce x e} (o : Issue.Occurrence ram f nonce x e) : Hit ram f nonce x e := by
  obtain ⟨n,s,t,fs,y,w,b,j,z,g,d,_,clean,bill⟩ := o
  obtain ⟨dst,r⟩ := receipt d g
  exact ⟨n,s,t,fs,z,y,w,b,j,dst,d,r,clean,bill⟩

end FormLang.Architecture.ServiceResidentWitnessElf.Transfer

namespace FormLang.Architecture.ServiceResidentWitnessElf.Issue

/-- Apply to the result of the terminal relay in Grant.execute_issued.
The controller-to-guest extension reuses the ordered CPUs and device indices.
It does not assume another execution, status stream or interrupt supply. -/
theorem Result.transfers {ram origin f h b bs t u n st j y v z rs xs a k}
    (r : Result ram origin f h b bs t u n st j y v z rs xs a k) :
    Packet.Each (Transfer.Hit ram f h.nonce) t.entries xs :=
  r.hits.map fun _ _ => Transfer.hit

#print axioms Result.transfers

end FormLang.Architecture.ServiceResidentWitnessElf.Issue
