import FormLang.Stage2.HostPortGuestDeep
import FormLang.Stage2.SimdGuestInputs

/-! One ordinary RAM translation for *both* arenas, the dispatch CALL
slot, the nested 27-register bank and even a maximum-length logger. The
physical bytes of each word are scattered. Nothing is required of initial
RAM outside the installed outer return word. -/
namespace FormLang.Stage2.HostPort.Witness
open Hardware.MemoryAccess LinuxSeed
open LinuxExec.Staging (env phys ps)
open LinuxExec (bank)
open SimdGuest.Host (lower)
open SimdGuest.Host.Witness (window initial)

private abbrev sp := LinuxExec.Staging.stack

private theorem check_eq {a : Nat} (h : a < 2^47) (k : Access) : check env k a = .ok (phys a) := by
  have va : ¬a ≥ 2^47 := by omega
  have pa : ¬phys a ≥ 2^48 := by unfold phys; omega
  cases k <;> simp [check,env,va,pa] <;> rfl

private theorem apart {a b p : Nat} (range : a + 8 ≤ b ∨ b + 8 ≤ a)
    (hit : p ∈ ps a) : p ∉ ps b := by
  intro other
  obtain ⟨i,hi,eq⟩ := List.mem_range'.mp hit
  obtain ⟨j,hj,eq'⟩ := List.mem_range'.mp other
  unfold phys at eq eq'; omega

theorem stack : Stack window := by
  have slot (k : Access) : resolve env k (sp-8) 8 = .ok (ps (sp-8)) := by
    apply (resolve_ok_iff ..).mpr
    refine ⟨List.length_range',?_⟩
    intro i hi
    unfold ps at hi ⊢
    rw [List.length_range'] at hi
    rw [List.getElem_range',check_eq (by unfold sp LinuxExec.Staging.stack; omega)]
    unfold phys; congr 1; omega
  refine ⟨by decide,slot .read,slot .write,List.nodup_range' 2,?_,?_,?_⟩
  · intro p hp
    exact apart (a := sp) (b := sp-8) (.inr (by decide)) hp
  · intro r _ p hp
    exact apart (a := bank sp r) (b := sp-8) (.inr (by unfold bank; omega)) hp
  · intro i hi p hp
    apply apart (a := lower i) (b := sp-8) _ hp
    unfold lower hostBase sp LinuxExec.Staging.stack
    unfold hostWords at hi; omega

private theorem byte {a : Nat} (hi : a < window.sp-8) : stackByte window a = phys a := by
  have bound : a < 2^47 := Nat.lt_trans hi (by decide)
  change (check env .write a).toOption.getD 0 = _
  rw [check_eq bound]; rfl

private theorem absent {a b : Nat} (range : a < b ∨ b+8 ≤ a) : phys a ∉ ps b := by
  intro hit
  obtain ⟨i,hi,eq⟩ := List.mem_range'.mp hit
  unfold phys at eq; omega

theorem deep {len : Nat} (hi : len ≤ 131072) : Deep window len := by
  have room : hostBase + 8*hostWords ≤ window.sp-8-len := by
    have : hostBase + 8*hostWords ≤ window.sp-8-131072 := by decide
    omega
  refine ⟨room,?_,?_,?_,?_⟩
  · intro a _ ha k
    rw [byte ha]; exact check_eq (Nat.lt_trans ha (by decide)) k
  · intro a lo ha i h
    rw [byte ha]
    exact absent (b := lower i) (.inr (by unfold lower; omega))
  · intro a _ ha
    rw [byte ha]
    exact ⟨absent (b := window.sp) (.inl (by omega)), absent (b := window.sp-8) (.inl ha),
      fun r _ => absent (b := bank window.sp r) (.inl (by unfold bank; omega))⟩
  · intro a b _ ha _ hb eq
    rw [byte ha,byte hb] at eq
    unfold phys at eq; omega

theorem ready (m : Ram) : Entry window (initial m) ∧ Stack window ∧ Deep window 248 :=
  ⟨SimdGuest.Host.Witness.entry m,stack,deep (by decide)⟩

end FormLang.Stage2.HostPort.Witness
