import FormLang.Architecture.ServiceResidentIssueExecution

namespace FormLang.Architecture.ServiceResidentWitnessElf.Issue
open Backend.X64
open Dispatch.Low (touch)
open Scrub.Low (byte)
open Admission (account bankLayout)
open Gate (S)
open Packet (data Code)
private theorem spilled {x z : XSt} {i} (m : z.m.mem = spill x.m.mem i) :
    account bankLayout z i = account bankLayout x i := by
  change Sys.KService.Account.mk (z.m.mem (0x11b800+16*i)) (z.m.mem (0x11b808+16*i)) = _
  rw [m]
  simp only [spill,X86.upd]
  rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega)]
  rfl

private theorem parsed {ram f nonce x e y q} (o : At ram f nonce x e)
    (r : Packet.Checked x y e) (ok : e.frame.decode = some q) : ∃ w, Execution x e y w := by
  obtain ⟨z,readPath,m,ax,cx,dx,si,mode,r9,len⟩ := read o.1 r ok
  have c : Code z.m.mem := o.1.code.keep fun a lo _ => readPath.keep a (by
    have := r.row.owner
    unfold Away
    omega) |>.trans (congrFun r.result.path.frame.mem a)
  obtain ⟨w,t⟩ := decision (q := q) c r.row.owner ax dx si mode len (spilled m) (o.2 _ r.row.owner)
  have chosen : choice x e = Admission.decideRow bankLayout (current x e) (some q) := by
    rw [choice,Admission.choose,Admission.parsed r.row,ok]; rfl
  refine ⟨w,r,?_,?_,?_,?_⟩
  · rw [ticks,beginAt,chosen,ok]
    exact readPath.join t.path
  · rw [chosen,backing,ok]
    exact t.mem.trans (by change writes z.m.mem _ _ _ = _; rw [m]; rfl)
  · rw [chosen]; exact t.reply
  · intro v paid
    rw [chosen] at paid
    obtain ⟨a,b,u,p,mu,last⟩ := t.paid _ paid
    refine ⟨a.trans cx,b.trans r9,u,?_,?_,last⟩
    · rw [ticks,beginAt,ok,charge]
      have bound : 1 ≤ cost (current x e) q := by
        unfold cost
        repeat' first | split | decide
      rw [show 69 + cost (current x e) q - 1 = 69 + (cost (current x e) q - 1) by omega]
      exact readPath.join p
    · rw [backing,ok]
      exact mu.trans (by change X86.upd z.m.mem _ _ = _; rw [m]; rfl)

/-- No independent success premise. Malformed frames go through both
common refusal instructions, and skip the epoch load and all stores. -/
theorem admit {ram f nonce x e y} (o : At ram f nonce x e) (r : Packet.Checked x y e) :
    ∃ w, Execution x e y w := by
  cases eq : e.frame.decode with
  | some q => exact parsed o r eq
  | none =>
    have m : y.m.mem = x.m.mem := r.result.path.frame.mem
    have c : Code y.m.mem := m.symm ▸ o.1.code
    obtain ⟨w,p,mw,ws,w8⟩ := fail (text c) e.frame.owner
    have no : choice x e = .reject := (r.refused eq).1
    refine ⟨w,r,?_,?_,?_,?_⟩
    · rw [ticks,beginAt,eq,no]; exact p
    · rw [backing,eq,no]; exact mw.trans m
    · rw [no]; exact ⟨ws,w8⟩
    · rw [no]; exact fun _ bad => nomatch bad

#print axioms admit

end FormLang.Architecture.ServiceResidentWitnessElf.Issue
