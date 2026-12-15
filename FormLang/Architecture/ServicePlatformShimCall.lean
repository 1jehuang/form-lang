import FormLang.Architecture.ServicePlatformShimHeader

namespace FormLang.Architecture.ServicePlatformShimCall
open Backend.X64 BootByteWalk
open ServicePlatformShimLive (Live)
open ServicePlatformShimHeader (Chain)
open ServicePlatformShimStep (Path act)
open ServicePlatformUserTables (Tables)

def args (x : XSt) := Guest.Shim.shift (x.set 6 (x.r 12 + 24))

def target (x : XSt) (m : Bytes) :=
  ServicePlatformFirstData.replace ((args x).set RSP 0x204ff8)
    (ServicePlatformShimStack.post m .a 0x200039)

theorem setup {x m} (h : Live x m) : Chain m 0x20002b x 0x200034 (args x) 2 := by
  have lea : Live (x.set 6 (x.r 12 + 24)) m := h.regs rfl h.cpl h.pk rfl rfl rfl
  have shifted : Live (args x) m := lea.regs rfl lea.cpl lea.pk rfl rfl rfl
  refine .cons (q := 0x200030) h ?_ (.cons lea ?_ (.done shifted))
  · rw [h.code (op := .lea24) (n := 5) (by decide) (by decide) rfl]; rfl
  · rw [lea.code (op := .shr3) (n := 4) (by decide) (by decide) rfl]; rfl

theorem call {x m} (h : Live x m) :
    Path 0x20002b x m 0x200050 (target x m) (ServicePlatformShimStack.post m .a 0x200039) 3 ∧
    Tables (ServicePlatformShimStack.post m .a 0x200039) := by
  have c := setup h
  have shifted := c.live
  obtain ⟨push, walked⟩ := ServicePlatformShimStack.write shifted.tables .a 0x200039
    shifted.root shifted.cpl shifted.pk
  refine ⟨?_, ServicePlatformShimMark.written walked .a 0x200039⟩
  refine c.path.append (n := 1) (.cons ?_ .done)
  rw [shifted.code (op := .call 23) (n := 5) (by decide) (by decide) rfl, act, shifted.sp]
  simp only [guard, show 8 ≤ 0x205000 by decide, ↓reduceIte, pure, Option.bind_eq_bind,
    Option.bind_some, show 0x205000 - 8 = 0x204ff8 by decide,
    show 0x200034 + 5 = 0x200039 by decide, push]
  rfl

#print axioms call
end FormLang.Architecture.ServicePlatformShimCall
