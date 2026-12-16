import FormLang.Architecture.ServiceResidentIssueSave
import FormLang.Architecture.ServiceResidentIssueRestore
import FormLang.Architecture.ServiceResidentIssueLoop
import FormLang.Architecture.ServiceResidentIssuePolicy
import FormLang.Architecture.ServiceResidentIssueFrame
import FormLang.Architecture.ServiceResidentIssueRegisters

namespace FormLang.Architecture.ServiceResidentWitnessElf.Issue
open Backend.X64
open Dispatch.Low (touch)
open Scrub.Low (byte)
open Admission (account bankLayout)
open Gate (S)
open Packet (data Code)
private theorem ticket {x y : XSt} {i} (m : y.m.mem = spill x.m.mem i)
    (a n : Nat) (lo : 0x11c100 ≤ a) : Admission.little 8 y a n = Admission.little 8 x a n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    have eq : byte y a = byte x a := by
      unfold byte cell
      rw [m]
      simp only [spill,X86.upd]
      rw [ite_eq_right (by omega),ite_eq_right (by omega)]
    rw [Admission.little,Admission.little,eq,ih _ (by omega)]

private theorem spill_code {x y : XSt} {i} (c : Code x.m.mem)
    (m : y.m.mem = spill x.m.mem i) : Code y.m.mem := by
  apply c.keep
  intro a lo hi
  rw [m]
  simp only [spill,X86.upd]
  rw [ite_eq_right (by omega),ite_eq_right (by omega)]

/-- Reconstruct the epoch from the actual eight packet bytes after both
stack stores, restoring the owner and the original dispatch pointer. -/
theorem read {ram f nonce x e y q} (o : Packet.Origin ram f nonce x e)
    (r : Packet.Checked x y e) (ok : e.frame.decode = some q) :
    ∃ z : XSt, Trail e.frame.owner 69 (entry y) ⟨0x11e682,z⟩ ∧
      z.m.mem = spill x.m.mem e.frame.owner ∧ z.r 0 = q.epoch ∧ z.r 1 = data e.frame.owner ∧
      z.r 2 = e.frame.owner ∧ z.r 6 = 1 ∧ z.r 8 = (if q.cancel then 1 else 0) ∧
      z.r 9 = 0 ∧ z.r 11 = q.code.length := by
  obtain ⟨sp,r9,cx,dx,_,si,r8,_,r11,ep⟩ := regs o r ok
  have fr : Packet.Frame x y := r.result.path.frame
  have cy : Code y.m.mem := fr.mem.symm ▸ o.code
  have small : (if q.cancel then 1 else 0 : Nat) ≤ 1 := by split <;> decide
  obtain ⟨a,p,ma,base,idx,acc,tag,mode⟩ := save (text cy) r.row.owner sp r9 dx cx si r8 small
  change a.m.mem = spill y.m.mem e.frame.owner at ma
  have ca := spill_code cy ma
  obtain ⟨b,l,mb,si',_,ax,tag',mode'⟩ := loop (text ca) r.row.owner base idx acc 8 (by decide)
  have pre := p.join l
  have spb : b.r RSP = 0x11af90 := (pre.regs RSP (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)).trans sp
  have cb : Code b.m.mem := mb.symm ▸ ca
  obtain ⟨z,last,mz,ax',cx',dx',sz,mz8,z9⟩ := restore (x := b) (text cb) r.row.owner spb
    (by rw [mb,ma]; rfl) (by rw [mb,ma]; rfl) si' (tag'.trans tag) (mode'.trans mode) small
  have path := pre.join last
  refine ⟨z,path,?_,?_,cx',dx',sz,mz8,z9,?_⟩
  · rw [mz,mb,ma,fr.mem]
  · exact ax'.trans (ax.trans ((ticket ma _ _ (by unfold data; omega)).trans ep.symm))
  · exact (path.regs 11 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)).trans r11

#print axioms read

end FormLang.Architecture.ServiceResidentWitnessElf.Issue
