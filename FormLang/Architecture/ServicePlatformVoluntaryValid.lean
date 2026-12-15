import FormLang.Architecture.ServicePlatformVoluntaryStep

namespace FormLang.Architecture.ServicePlatformVoluntaryValid
open Backend.X64 ServicePlatformVoluntaryStep
open ServicePlatformFrontSave (flags)
open ServicePlatformFrontStep (cmp)

private theorem notAbove {a b : Nat} (h : a ≤ b) :
    (!decide (a < b) && !decide (a = b)) = false := by
  rcases Nat.lt_or_eq_of_le h with lt | eq <;> simp [*]

theorem validate {m} {x : XSt} (txt : ServicePlatformYieldText.Text m)
    (ss : x.m.mem (x.r RSP+168) = 0x1b)
    (lo : 0x204000 ≤ x.m.mem (x.r RSP+160))
    (hi : x.m.mem (x.r RSP+160) ≤ 0x205000)
    (first : 0x200000 ≤ x.m.mem (x.r RSP+136))
    (last : x.m.mem (x.r RSP+136) < 0x201000) :
    Path m ⟨x,0x1002b7,0,[]⟩ ⟨kept x,0x1002fd,0,[]⟩ 11 := by
  obtain ⟨a,b,c,d,e,f,g,h,i,j,k⟩ := ServicePlatformVoluntaryDecode.sites txt
  have sp := Nat.mod_eq_of_lt (show x.m.mem (x.r RSP+160) < 2^64 by omega)
  have ip := Nat.mod_eq_of_lt (show x.m.mem (x.r RSP+136) < 2^64 by omega)
  simp only [XSt.r, Nat.reducePow] at ss lo hi first last sp ip
  refine .step a (.step b ?_)
  simp only [act, cmp, flags, XSt.r, ss, decide_true, ↓reduceIte]
  refine .step c (.step d ?_)
  simp only [act, cmp, flags, XSt.r, sp, Nat.reducePow, Nat.reduceMod, Nat.not_lt_of_le lo, decide_false, Bool.false_eq_true, ↓reduceIte]
  refine .step e (.step f ?_)
  simp only [act, cmp, flags, XSt.r, sp, Nat.reducePow, Nat.reduceMod, notAbove hi, Bool.false_eq_true, ↓reduceIte]
  refine .step g (.step h ?_)
  simp only [act, cmp, flags, XSt.r, ip, Nat.reducePow, Nat.reduceMod, Nat.not_lt_of_le first, decide_false, Bool.false_eq_true, ↓reduceIte]
  refine .step i (.step j ?_)
  simp only [act, cmp, flags, XSt.r, ip, Nat.reducePow, Nat.reduceMod, last, Nat.ne_of_lt last, decide_true, decide_false, ↓reduceIte]
  exact .step k (.refl _)

#print axioms validate
end FormLang.Architecture.ServicePlatformVoluntaryValid
