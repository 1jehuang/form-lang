import FormLang.Sys.KBootQuota
import FormLang.Backend.X64ResetLow
import FormLang.Backend.X64Guest

/-! Two low-address scrub calls in either order. A switch may replace all
non-memory fields and perform arbitrary memory updates *except* to the already
retired tenant's two pages. The hot caller contract is explicit. CPU timing,
translation refill, the intervening supervisor, and actual delivery of both
returns are not proved by this theorem. -/
namespace FormLang.Backend.X64.Scrub.Low
open Sys KBootPages Architecture

structure Prepared (b : ByteArray) (j : Tenant) (s : XSt) : Prop where
  layout : Placement.layout b j
  path : loaded b j s
  cpl : s.m.cpl = 0
  warm : ∀ a, used j a → X86.look s.m.tlb (X86.pcid s.m) (X86.vpn a) =
    some (X86.enc (leaf j a) true)
  ptr : s.r 7 = entry b (root j+6) 3 / 8
  len : s.r 6 = 1024
  sp : s.r RSP = stack j

/-- No success or cost assumption: every completed run has the same
retirement count and byte result, even on arbitrary dirty input. -/
theorem completed {b j x y n} (ok : PairedImage.accept b) (p : Prepared b j x)
    (r : XSteps reset 0 x 28 y n) :
    n = 11283 ∧ (∀ a, privateByte j a → byte y a = 0) ∧
    (∀ a, privateByte (peer j) a → byte y a = byte x a) ∧
    ∀ k a, root k*4096 ≤ a → a < (root k+4)*4096 → y.m.mem a = x.m.mem a := by
  obtain ⟨_,_,w,run,result,_,zero,other⟩ := paired ok p.layout p.path p.cpl p.warm p.ptr p.len p.sp
  obtain ⟨rfl,rfl⟩ := ret_det (show fetchX reset 28 = some .ret by rfl) r run
  exact ⟨rfl,zero,other,tables_preserved result⟩

/-- The second call may use a different CR3 and its own stack. No global
memory equality is required across the switch. -/
theorem both_cleared {b j x y v w n m} (ok : PairedImage.accept b)
    (a : Prepared b j x) (firstRun : XSteps reset 0 x 28 y n)
    (keep : ∀ i, privateByte j i → byte v i = byte y i)
    (d : Prepared b (peer j) v) (lastRun : XSteps reset 0 v 28 w m) :
    n+m = 22566 ∧ (∀ i, privateByte (peer j) i → byte y i = byte x i) ∧
    ∀ t i, privateByte t i → byte w i = 0 := by
  obtain ⟨rfl,zero,other,_⟩ := completed ok a firstRun
  obtain ⟨rfl,zero',other',_⟩ := completed ok d lastRun
  rw [show peer (peer j) = j by cases j <;> rfl] at other'
  refine ⟨rfl,other,?_⟩
  intro t i h
  have eq : t = j ∨ t = peer j := by cases t <;> cases j <;> first | exact .inl rfl | exact .inr rfl
  rcases eq with rfl|rfl
  · exact (other' i h).trans ((keep i h).trans (zero i h))
  · exact zero' i h

/-- The quota protocol counts physical words. Actual push slots are private
scratch and are intentionally excluded; the return address is not. -/
theorem quota_reset {i : Bool} {x y : XSt} {scratch m w : Nat → Nat}
    (r : Result (KBootQuota.job i) x y)
    (same : ∀ k, outside (KBootQuota.job i) (8*k) → x.m.mem (8*k) = m k)
    (spec : KBootQuota.Reset scratch m (KBootQuota.data i) 1024 w) :
    ∀ k, outside (KBootQuota.job i) (8*k) → y.m.mem (8*k) = w k := by
  obtain ⟨_,_,_,eq⟩ := spec
  have base : KBootQuota.data i = first (KBootQuota.job i) := by cases i <;> rfl
  intro k outsideStack
  rw [eq,base]
  split
  · have zero := r.clear (k - first (KBootQuota.job i)) (by omega)
    rw [show first (KBootQuota.job i) + (k - first (KBootQuota.job i)) = k by omega] at zero
    exact zero
  · rw [r.frame _ outsideStack (by intros; omega),same k outsideStack]

/-- Under the same live account, the low machine effects agree with the
reset immediately before the actual KAdmission.finish and stale reserve.
There is no assumption that either reset succeeded. -/
theorem quota_handoff {i : Bool} {x : XSt} {m fuel} (scratch : Nat → Nat)
    (active : KBootQuota.Held m i fuel false)
    (call : Call (KBootQuota.job i) x)
    (same : ∀ k, outside (KBootQuota.job i) (8*k) → x.m.mem (8*k) = m k) :
    ∃ y w n, XSteps reset 0 x 28 y 11283 ∧
      KBootQuota.Reset scratch m (KBootQuota.data i) 1024 w ∧
      (∀ k, outside (KBootQuota.job i) (8*k) → y.m.mem (8*k) = w k) ∧
      KBootQuota.Call scratch i .finish (KBootQuota.select w i) n 1 ∧
      KBootQuota.Held n i fuel true ∧ KBootQuota.Same (!i) m n ∧
      KBootQuota.Call scratch i .reserve n n 0 := by
  obtain ⟨y,path,_,res⟩ := wrapped call
  obtain ⟨n,⟨w,scrub,finish,_,reject⟩,done,peer,_⟩ := KBootQuota.retire scratch active
  exact ⟨y,w,n,path,scrub,quota_reset res same scrub,finish,done,peer,reject⟩

end FormLang.Backend.X64.Scrub.Low
