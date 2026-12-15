import FormLang.Architecture.ServicePlatformUserTables
import FormLang.Architecture.ServicePlatformUserTextWalk
import FormLang.Backend.X64Placement

namespace FormLang.Architecture.ServicePlatformShimData
open Sys.KBootPages BootByteWalk ServicePlatformUserTables Backend.X64
open ServicePlatformUserTextWalk (postAt private_walk)

def post (m : Bytes) (t : Tenant) := postAt m t (slot t)

/-- Fresh CPL3 word read. Eight-byte alignment keeps the word within one page. -/
def load (x : X86.MSt) (v : Nat) (m : Bytes) : Option (Nat × Bytes) := do
  guard (x.cpl = 3)
  guard (v % 8 = 0)
  let (leaf, _, ram) := walkBytes v 3 x.cr3 true true false m
  let L ← leaf
  guard (X86.allowed x false L.w L.u L.pk)
  return (word ram (L.frame + v % 4096), ram)

theorem off (m : Bytes) (t : Tenant) (a : Nat)
    (outside : a < root t*4096 ∨ root t*4096+16384 ≤ a) : post m t a = m a := by
  have bound : slot t < 512 := by cases t <;> decide
  simp only [post, postAt, access, mark, ite_eq_right (show a ≠ root t*4096+12288+8*slot t by omega),
    ite_eq_right (show a ≠ root t*4096+8192+8 by omega),
    ite_eq_right (show a ≠ root t*4096+4096 by omega), ite_eq_right (show a ≠ root t*4096 by omega)]

private theorem data (m : Bytes) (t : Tenant) (d : Nat) :
    word (post m t) (Placement.dataPA t+d) = word m (Placement.dataPA t+d) := by
  have frame (a n : Nat) (lo : root t*4096+16384 ≤ a) :
      readLE (post m t) a n = readLE m a n := by
    induction n generalizing a with
    | zero => rfl
    | succ n ih => rw [readLE, readLE.eq_2 m a n, off m t a (.inr lo), ih _ (by omega)]
  exact frame _ 8 (by unfold Placement.dataPA; omega)

theorem read {m : Bytes} {x : X86.MSt} (h : Tables m) (t : Tenant) (d : Nat)
    (rootEq : x.cr3 = root t *4096) (user : x.cpl = 3) (pk : x.pkru = 0)
    (small : d < 4096) (al : d%8 = 0) :
    load x (Placement.dataVA t+d) m = some (word m (Placement.dataPA t+d),post m t) ∧
    Tables (post m t) := by
  have walk := private_walk t (slot t) (Placement.dataVA t+d) (.inl rfl)
    (Nat.le_add_right _ _) (Nat.add_lt_add_left small _) (h t)
  constructor
  · have align : (Placement.dataVA t+d)%8 = 0 := by unfold Placement.dataVA; omega
    have offset : (Placement.dataVA t+d)%4096 = d := by unfold Placement.dataVA; omega
    have ne : slot t ≠ 4 := by cases t <;> decide
    have ok : X86.allowed x false true true 0 = true := by simp [X86.allowed, user, pk]
    rw [← data m t d]
    simp [load, guard, user, align, rootEq, walk, ok, offset, ne, post, Placement.dataPA]
  · have next := h.walk (Placement.dataVA t+d) t
    rw [walk] at next
    exact next

end FormLang.Architecture.ServicePlatformShimData
