import FormLang.Machine.BootTables

/-! Injectivity for the decoder used by long mode entry and trap dispatch.
No assumption that bytes outside the file are zero. -/
namespace FormLang.Machine.BootRead
open BootTables

variable {f g : Image} {p n x y : Nat}

private theorem last (h : readLE f p (n+1) = some x) :
    ∃ (b : UInt8) (s : Nat), f[index (p+n)]? = some b ∧ readLE f p n = some s ∧
      x = s + 256^n * b.toNat := by
  cases b : f[index (p+n)]? <;> simp [readLE,b] at h
  cases s : readLE f p n <;> simp [s] at h
  exact ⟨_,_,rfl,rfl,h.symm⟩

theorem bound (h : readLE f p n = some x) : x < 256^n := by
  induction n generalizing x with
  | zero => simp [readLE] at h; omega
  | succ n ih =>
    obtain ⟨b,s,_,hs,rfl⟩ := last h
    have e : b.toNat + 1 ≤ 256 := b.toNat_lt
    have m := Nat.mul_le_mul_left (256^n) e
    rw [Nat.mul_add, Nat.mul_one] at m
    rw [Nat.pow_succ]
    have := ih hs
    omega

private theorem digit (d a b c e : Nat) (u : a < d) (v : b < d)
    (h : a + d * c = b + d * e) : a = b ∧ c = e := by
  have t := congrArg (· % d) h
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt u, Nat.mod_eq_of_lt v] at t
  exact ⟨t,Nat.eq_of_mul_eq_mul_left (by omega : 0 < d) (by omega)⟩

theorem unique (h : readLE f p n = some x) (j : readLE g p n = some x)
    {i : Nat} (lt : i < n) : f[index (p+i)]? = g[index (p+i)]? := by
  induction n generalizing x with
  | zero => omega
  | succ n ih =>
    obtain ⟨a,u,fa,fu,rfl⟩ := last h
    obtain ⟨b,v,gb,gv,e⟩ := last j
    obtain ⟨rfl,w⟩ := digit _ _ _ _ _ (bound fu) (bound gv) e
    by_cases k : i = n
    · rw [k,fa,gb,UInt8.toNat_inj.mp w]
    · exact ih fu gv (by omega)

theorem signed_eq (h : readLE f p n = some x) (j : readLE g p n = some y)
    (e : signed n x = signed n y) : x = y := by
  have hx := bound h
  have hy := bound j
  have hp : (256 : Int)^n = ((256^n : Nat) : Int) := by simp
  unfold signed at e
  split at e <;> split at e <;> omega

theorem text (h : readLE f p n = some x) (j : readLE g p n = some x)
    {a : Nat} (start : 0x100000 ≤ p) (lo : p ≤ a) (hi : a < p + n) (top : a < 0x122000) :
    f[a - 0xff000]? = g[a - 0xff000]? := by
  have v := unique h j (i := a-p) (by omega)
  rw [Nat.add_sub_of_le lo,index,ite_eq_left top,show 4096 + (a - 0x100000) = a - 0xff000 by omega] at v
  exact v

end FormLang.Machine.BootRead
