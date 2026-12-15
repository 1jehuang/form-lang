import FormLang.Architecture.ServicePlatformDoneLive

namespace FormLang.Architecture.ServicePlatformDoneRead
open BootSerialReturn ServicePlatformDoneLive ServicePlatformDoneStep
open ServicePlatformInitBytes (byte)

/-- Execute LODSB, TEST AL,AL and JZ from the live message cursor. -/
theorem load (lsr : Nat → Nat) {s : BootSerialReturn.S} {i : Nat} {c : UInt8}
    (h : Live s) (pc : s.pc = 0x10105a) (ptr : s.x.r 6 = 0x100d94+i)
    (hi : i < 16) (read : byte s.x (0x100d94+i) = c) :
    ∃ t, Path lsr s t 3 ∧ t.pc = (if c = 0 then 0x101066 else 0x10105f) ∧
      t.x.r 6 = 0x100d94+(i+1) ∧ t.x.r 3 = s.x.r 3 ∧ BootSerialReturn.al t.x = c.toNat ∧
      t.reads = s.reads ∧ t.log = s.log ∧ Live t ∧ Off s t := by
  obtain ⟨_,_,_,_,_,lods,test,jz,_⟩ := ServicePlatformDoneDecode.sites h.text
  let a := act s 1 .lods
  let b := act a 2 .test
  let t := act b 2 (.jz 7)
  have pa : a.pc = 0x10105b := congrArg (· + 1) pc
  have pb : b.pc = 0x10105d := congrArg (· + 2) pa
  have value : al a.x = c.toNat := by
    change al (setAl s.x (byte s.x (s.x.r 6)).toNat) = _
    rw [al_setAl,ptr,read,Nat.mod_eq_of_lt c.toNat_lt]
  refine ⟨t,.step (site lsr pc (by decide) lods) (.step (site lsr pa (by decide) test)
    (.one (site lsr pb (by decide) jz))),?_,?_,rfl,value,rfl,rfl,?_,fun _ _ => rfl⟩
  · change (if decide (al a.x = 0) then jump (b.pc + 2) 7 else b.pc + 2) = _
    rw [value,pb]
    simp only [decide_eq_true_eq, show c.toNat = 0 ↔ c = 0 from @UInt8.toNat_inj c 0]
    rfl
  · change (if s.x.df then (s.x.r 6 + 2^64 - 1) % 2^64 else (s.x.r 6 + 1) % 2^64) = _
    rw [h.ready.df,ptr,ite_eq_right (by decide),Nat.mod_eq_of_lt (by omega),Nat.add_assoc]
  · exact ⟨⟨h.ready.sp,h.ready.df,h.ready.hit⟩,h.text,h.uart⟩

#print axioms load
end FormLang.Architecture.ServicePlatformDoneRead
