import FormLang.Architecture.ServicePlatformUserFetch
import FormLang.Architecture.ServicePlatformShimDecoder

namespace FormLang.Architecture.ServicePlatformShimFetch
open BootByteWalk Sys.KBootPages Backend.X64 ServicePlatformUserTables

def window (cr3 pc : Nat) (m : Bytes) : Nat → Option (List Nat × Bytes)
  | 0 => some ([], m)
  | k + 1 => do
    let (b, next) ← ServicePlatformUserFetch.read cr3 pc m
    let (bs, last) ← window cr3 (pc + 1) next k
    return (b.toNat :: bs, last)

/-- The caller checks privilege and selects the root. Every byte gets a fresh walk. -/
def fetch (cr3 pc : Nat) (m : Bytes) : Option (Guest.Shim.Op × Nat × Bytes) := do
  let (bs, last) ← window cr3 pc m 7
  let (op, n) ← Guest.Shim.decode bs
  return (op, n, last)

/-- A window wholly within the user text page reads the identity-mapped bytes. -/
theorem window_text {m : Bytes} (t : Tenant) (h : Tables m)
    (fixed : ServicePlatformUserTextWalk.post m t = m) (k pc : Nat)
    (lo : 0x200000 ≤ pc) (hi : pc + k ≤ 0x201000) :
    window (root t * 4096) pc m k = some ((ServiceLoader.block m pc k).map UInt8.toNat, m) := by
  induction k generalizing pc with
  | zero => simp [window, ServiceLoader.block]
  | succ k ih =>
    have r := (ServicePlatformUserFetch.read_text h t pc lo (by omega)).1
    rw [fixed] at r
    rw [window, r]
    simp only [Option.bind_eq_bind, Option.bind_some, ih (pc + 1) (by omega) (by omega),
      ServiceLoader.block, List.ofFn_succ, Fin.val_zero, Fin.val_succ, Nat.add_zero,
      Nat.add_right_comm pc 1, List.map_cons]
    <;> rfl

private theorem window_eq {m : Bytes} (t : Tenant) (h : Tables m)
    (fixed : ServicePlatformUserTextWalk.post m t = m) (k pc : Nat)
    (lo : 0x200000 ≤ pc) (hi : pc + k ≤ 0x200050) :
    window (root t * 4096) pc m k = some
      ((((ServiceLoader.block m 0x200000 80).drop (pc - 0x200000)).map UInt8.toNat).take k, m) := by
  rw [window_text t h fixed k pc lo (by omega)]
  congr 2
  apply List.ext_getElem
  · simp only [List.length_map, List.length_take, List.length_drop, ServiceLoader.block,
      List.length_ofFn]
    omega
  · intro i _ _
    simp only [List.getElem_take, List.getElem_map, List.getElem_drop, ServiceLoader.block,
      List.getElem_ofFn, ← Nat.add_assoc, Nat.add_sub_of_le lo]

private theorem decode_seven {bs : List Nat} {op : Guest.Shim.Op} {n : Nat}
    (dec : Guest.Shim.decode bs = some (op,n)) :
    Guest.Shim.decode (bs.take 7) = some (op,n) := by
  have short := (ServicePlatformShimDecoder.length dec).2.1
  have d := ServicePlatformShimDecoder.tail dec ((bs.take 7).drop n)
  have takeEq : (bs.take 7).take n = bs.take n := by
    rw [List.take_take, Nat.min_eq_left short]
  rwa [← takeEq, List.take_append_drop] at d

private theorem of_window {cr3 pc n : Nat} {m : Bytes} {bs : List Nat} {op : Guest.Shim.Op}
    (w : window cr3 pc m 7 = some (bs, m)) (d : Guest.Shim.decode bs = some (op,n)) :
    fetch cr3 pc m = some (op,n,m) := by
  unfold fetch
  rw [w]
  simp only [Option.bind_eq_bind, Option.bind_some, d]
  <;> rfl

theorem fetch_eq {m : Bytes} {pc n : Nat} {op : Guest.Shim.Op} (t : Tenant) (h : Tables m)
    (fixed : ServicePlatformUserTextWalk.post m t = m) (lo : 0x200000 ≤ pc)
    (hi : pc + 7 ≤ 0x200050)
    (dec : Guest.Shim.fetch (ServiceLoader.block m 0x200000 80) pc = some (op,n)) :
    fetch (root t * 4096) pc m = some (op,n,m) := by
  apply of_window (window_eq t h fixed 7 pc lo hi)
  apply decode_seven
  unfold Guest.Shim.fetch at dec
  exact (ite_eq_right (Nat.not_lt.mpr lo)).symm.trans dec

#print axioms window_text
#print axioms fetch_eq
end FormLang.Architecture.ServicePlatformShimFetch
