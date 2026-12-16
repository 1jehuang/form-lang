import FormLang.Architecture.ServiceResidentGateSweep
import FormLang.Architecture.ServiceResidentGateHead
import FormLang.Architecture.ServiceResidentGateRestore

namespace FormLang.Architecture.ServiceResidentWitnessElf.Gate
open Backend.X64
open Dispatch.Low (Hit Stable touch)
open Sys.KReady.X64 (addr view)
open Sys.Kernel (CUR)
open Sys.KResident hiding Bytes
open Sys.KReady.Progress (Call Round Rounds)
open BootByteWalk (Bytes)

/-- One charge and one list of rounds for the first loaded sweep and the
unmodified subsequent turns. Neither the application price nor the boot
clock is an input to the scheduler-price bound. -/
def Across (ram : Bytes) (f : Controller.Inputs) (h : Header) (y : XSt)
    (b : Batch) (bs : List Batch) (es : List Entry) (u : State) (z : XSt) (k : Nat) : Prop :=
  ∃ r rs mid j l tail,
    Rounds (Sys.Kernel.rec 15) ((b::bs).map Batch.mask) (r::rs) (Sys.Kernel.rec u.cursor) ∧
    es = (play h.start b).entries ++ tail ∧ k = j+l ∧
    Serving ram f h.nonce r.last y r.hits (play h.start b).entries mid (price [r]) j ∧
    Following ram f h (play h.start b).after mid bs rs tail z (price rs) l ∧
    price (r::rs) = price [r] + price rs ∧ 335*(b::bs).length ≤ price (r::rs) ∧
    price (r::rs) ≤ 1175*(b::bs).length ∧ Text z.m.mem

theorem across {ram f h y v b bs es u z k} (p : Submit.Picked h b y v)
    (a : Submit.Completion ram f h (Enroll.machine y) b bs es u z k)
    (text : Text (Enroll.machine v).m.mem) : Across ram f h (Enroll.machine y) b bs es u z k := by
  obtain ⟨e,tail,_,_,eq,_⟩ := p.first
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,⟨_,pick⟩,_,d,_⟩ := head a eq
  have start := restore p (pick.frame.sp.symm.trans d.before.sp) text
  obtain ⟨r,rs,mid,j,l,moreEntries,order,entries,cost,hits,next⟩ := a.path
  obtain ⟨first,t⟩ := sweep hits.steps start
  rw [← one] at first
  obtain ⟨later,last⟩ := follow next.steps t
  have budget := bounds order
  rw [List.length_map] at budget
  exact ⟨r,rs,mid,j,l,moreEntries,order,entries,cost,first,later,more _ _,
    budget.1,budget.2,last⟩

#print axioms Across
#print axioms across

end FormLang.Architecture.ServiceResidentWitnessElf.Gate
