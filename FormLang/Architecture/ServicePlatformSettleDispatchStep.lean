import FormLang.Architecture.ServicePlatformSettleDispatchDecode
import FormLang.Architecture.ServicePlatformSettleStep
import FormLang.Architecture.BootCallSite

namespace FormLang.Architecture.ServicePlatformSettleDispatchStep
open Backend.X64 BootByteWalk BootCallSite ServicePlatformSettleDispatchDecode
open BootSerialReturn (S)
open ServicePlatformSettleStep (atPC)

private def shr (x : XSt) (r : Nat) : XSt :=
  let v := x.r r
  { x.set r (v / 8) with cf := decide (v / 4 % 2 = 1), zf := decide (v / 8 = 0) }

def act (op : Op) (len : Nat) (s : S) : S :=
  let nx := s.pc + len
  let x := s.x
  match op with
  | .result a => atPC s (x.set 1 a) nx
  | .shr r => atPC s (shr x r) nx
  | .call target => atPC s (call x nx) target
  | .reload a => atPC s (exec1 (.ld 0 0) (x.set 0 a)) nx
  | .test => atPC s (exec1 (.test 0) x) nx
  | .jz target => atPC s x (if x.zf then target else nx)

abbrev Path (m : Bytes) := ServicePlatformControl.Path (fetch m) act

private theorem overwrite (x : XSt) (v : Nat) :
    arguments service (x.set 1 v) = arguments service x := by
  simp only [arguments, XSt.set, XSt.r, X86.upd]
  congr 2
  funext r
  by_cases h : r = 1 <;> simp [X86.upd, h]

private theorem other (x : XSt) {r q : Nat} (h : q ≠ r) : (shr x r).r q = x.r q := by
  change (x.set r (x.r r / 8)).r q = _
  simp [h]

private theorem shifts (x : XSt) :
    shr (shr (shr (x.set 1 service.destination) 7) 6) 1 = arguments service (x.set 1 service.destination) := by
  rw [shr, other _ (by decide), other _ (by decide), set_r, ite_eq_left rfl]
  rw [shr, other _ (by decide)]
  rfl

theorem enter {m} (txt : ServicePlatformYieldText.Text m) (t : S) (x : XSt) :
    Path m (atPC t x 0x100310) (atPC t (issue service x) 0x100640) 5 := by
  obtain ⟨a,b,c,d,e,_⟩ := sites txt
  change fetch m 0x100310 = some (.result service.destination, 5) at a
  refine .step a (.step b (.step c (.step d ?_)))
  change Path m (atPC t (shr (shr (shr (x.set 1 service.destination) 7) 6) 1) 0x100321) _ 1
  rw [shifts, overwrite]
  exact .step e (.refl _)

theorem leave {m} (txt : ServicePlatformYieldText.Text m) (t : S) (z : XSt) :
    Path m (atPC t (exec1 .ret z) 0x100326) (atPC t (reload service z) (nextPC service z)) 3 := by
  obtain ⟨_,_,_,_,_,a,b,c⟩ := sites txt
  exact .step a (.step b (.step c (.refl _)))

#print axioms enter
#print axioms leave

end FormLang.Architecture.ServicePlatformSettleDispatchStep
