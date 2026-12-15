import FormLang.Architecture.ServicePlatformSettleStep

namespace FormLang.Architecture.ServicePlatformSettleChecks
open ServicePlatformSettleStep Backend.X64 ServicePlatformSettleABI
open ServicePlatformSettleDecode
open Sys.KBootQuota (addr)
open ServicePlatformInitABI (tested)
open Dispatch.Low (touch)

def checked (i : Bool) (x : XSt) : XSt :=
  tested (touch (touch (touch x (8*(addr i+1))) (8*(addr i+2))) (8*(addr i+3)))

variable {m : BootByteWalk.Bytes} {i : Bool} {x : XSt} {n : Sys.KAdmission.Mem}

private theorem pair {pc a v : Nat} (t : BootSerialReturn.S)
    (f : fetch m pc = some (.check a v, 9))
    (j : fetch m (pc+9) = some (.jne 0x101050, 6)) (h : x.m.mem a = v) :
    Path m (atPC t x pc) (atPC t (tested (touch x a)) (pc+9+6)) 2 := by
  refine .step f ?_
  change Path m (atPC t (ServicePlatformFrontStep.cmp (touch x a) (x.m.mem a) v) (pc+9)) _ _
  rw [h]
  simp only [ServicePlatformFrontStep.cmp, Nat.lt_irrefl, decide_false, decide_true]
  exact .step j (.refl _)

theorem checks (txt : ServicePlatformYieldText.Text m) (s : State i x n)
    (paid : Sys.KBootQuota.Held n i 1 true) (bit : x.r 0 = 1) (t : BootSerialReturn.S) :
    Path m (atPC t x (finishPC i)) (atPC t (checked i x) (second i)) 8 := by
  have phase : x.m.mem (8*(addr i+1)) = 0 :=
    (s.view (addr i+1) (by cases i <;> unfold Quota.Low.Account <;> decide)).trans paid.2.2.phase
  have epoch : x.m.mem (8*(addr i+2)) = 1 :=
    (s.view (addr i+2) (by cases i <;> unfold Quota.Low.Account <;> decide)).trans paid.2.2.epoch
  have charge : x.m.mem (8*(addr i+3)) = 0 :=
    (s.view (addr i+3) (by cases i <;> unfold Quota.Low.Account <;> decide)).trans paid.2.2.charge
  cases i
  · obtain ⟨_,_,_,_,_,a,b,c,d,e,f,g,h,_⟩ := left txt
    refine .step a ?_
    change Path m (atPC t (ServicePlatformFrontStep.cmp x (x.r 0) 1) 0x100562) _ _
    rw [bit]
    exact .step b ((pair (x := tested x) t c d phase).trans
      ((pair (x := tested (touch x 0x600208)) t e f epoch).trans
        (pair (x := tested (touch (touch x 0x600208) 0x600210)) t g h charge)))
  · obtain ⟨_,_,_,_,_,a,b,c,d,e,f,g,h,_⟩ := right txt
    refine .step a ?_
    change Path m (atPC t (ServicePlatformFrontStep.cmp x (x.r 0) 1) 0x1005e8) _ _
    rw [bit]
    exact .step b ((pair (x := tested x) t c d phase).trans
      ((pair (x := tested (touch x 0x600240)) t e f epoch).trans
        (pair (x := tested (touch (touch x 0x600240) 0x600248)) t g h charge)))

private theorem touched (s : State i x n) (a : Nat) : State i (tested (touch x a)) n :=
  ⟨s.sp, s.all.move ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩, s.words, s.view, s.fits,
    s.reservation, s.small⟩

theorem ready (s : State i x n) : State i (checked i x) n :=
  touched (touched (touched s (8*(addr i+1))) (8*(addr i+2))) (8*(addr i+3))

#print axioms checks
#print axioms ready
end FormLang.Architecture.ServicePlatformSettleChecks
