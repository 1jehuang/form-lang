import FormLang.Architecture.ServiceResidentIssueSettled
import FormLang.Architecture.ServiceResidentIssuePublish
import FormLang.Architecture.ServiceResidentIssuePreserve
import FormLang.Architecture.ServiceResidentIssueResult
import FormLang.Architecture.ServiceResidentIssueNext
import FormLang.Architecture.ServiceResidentIssueMeasure
import FormLang.Architecture.ServiceResidentIssueAdmit

namespace FormLang.Architecture.ServiceResidentWitnessElf.Issue
open Backend.X64
open Dispatch.Low (touch)
open Scrub.Low (byte)
open Admission (account bankLayout)
open Gate (S)
open Packet (data Code)
open ServicePilotRecurring (counter)

variable {ram f nonce n s t fs x e v k y w b j}

private theorem post (a : Execution x e y w) (o : Packet.Origin ram f nonce x e)
    (d : Controller.Delivery ram f nonce n s t fs x e v k)
    (p : Service ram w (f n) (choice x e) e.response b j) :
    Admission.Post s t e.frame x b e.response j := by
  obtain ⟨held,r,_,_⟩ := a.live o d
  obtain ⟨answer,cost,count⟩ := p.measured
  have frame (u : Nat) (away : u < 0x11b800 ∨ 0x11b900 ≤ u)
      (lo : u = 0x117018 ∨ 0x11b020 ≤ u) : w.m.mem u = x.m.mem u :=
    (a.mirror u (by omega) (by omega)).trans (Admission.frame x a.parsed.row.owner u away)
  have c : counter w = counter x := frame _ (by decide) (by decide)
  rw [c] at count
  refine ⟨d.post.ledger,d.post.paidBefore,held.transport (fun u lo hi => p.frame _ (by omega) (.inl hi)),
    p.ready r,answer,cost,count,?_,?_,p.erasure a.flag⟩
  · intro u lo
    exact (p.frame u (by omega) (.inr lo)).trans (frame u (.inr (by omega)) (by omega))
  · intro u lo hi
    exact (p.frame u lo (.inl (by omega))).trans (frame u (.inl hi) (by omega))

/-- Re-establish the projected delivery postconditions on b, the result of
running from w. Neither v nor the earlier cost k is used as a substitute. -/
theorem settle (o : At ram f nonce x e) (r : Packet.Checked x y e)
    (d : Controller.Delivery ram f nonce n s t fs x e v k) :
    ∃ w b j, Settled ram f nonce n s t fs x e y w b j := by
  obtain ⟨w,a⟩ := admit o r
  obtain ⟨b,j,p⟩ := a.invoke o.1 d
  have result := post a o.1 d p
  have live := a.live o.1 d
  obtain ⟨c,out⟩ := publication d result
  obtain ⟨sp,mask,idx,reg⟩ := p.regs
  obtain ⟨u,m,i,g⟩ := a.regs
  exact ⟨w,b,j,o.1,⟨v,k,d⟩,a,live,p,result,p.fresh live.2.2.1,
    ⟨sp.trans u,mask.trans m,idx.trans i,reg.trans g⟩,c,out⟩

#print axioms settle

end FormLang.Architecture.ServiceResidentWitnessElf.Issue
