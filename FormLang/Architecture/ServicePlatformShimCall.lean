import FormLang.Architecture.ServicePlatformShimHeader

namespace FormLang.Architecture.ServicePlatformShimCall
open Backend.X64 Backend.X64ShippedAccept BootByteWalk Sys.KBootPages
open ServicePlatformShimLive (Live)
open ServicePlatformShimHeader (Chain ChainAt)
open ServicePlatformShimStep (Path act)
open ServicePlatformUserTables (Tables)

def args (x : XSt) := Guest.Shim.shift (x.set 6 (x.r 12 + 24))

def targetAt (t : Tenant) (x : XSt) (m : Bytes) :=
  ServicePlatformFirstData.replace ((args x).set RSP 0x204ff8)
    (ServicePlatformShimStack.post m t 0x200039)

theorem setup_at (t : Tenant) {x m} (h : Live x m t) : ChainAt t m 0x20002b x 0x200034 (args x) 2 := by
  have lea : Live (x.set 6 (x.r 12 + 24)) m t := h.regs rfl h.cpl h.pk rfl rfl rfl
  have shifted : Live (args x) m t := lea.regs rfl lea.cpl lea.pk rfl rfl rfl
  refine .cons (q := 0x200030) h ?_ (.cons lea ?_ (.done shifted))
  · rw [h.code (op := .lea24) (n := 5) (by decide) (by decide) rfl]; rfl
  · rw [lea.code (op := .shr3) (n := 4) (by decide) (by decide) rfl]; rfl

theorem call_at (t : Tenant) {x m} (h : Live x m t) :
    Path 0x20002b x m 0x200050 (targetAt t x m) (ServicePlatformShimStack.post m t 0x200039) 3 ∧
    Tables (ServicePlatformShimStack.post m t 0x200039) := by
  have c := setup_at t h
  have shifted := c.live
  obtain ⟨push, walked⟩ := ServicePlatformShimStack.write shifted.tables t 0x200039
    shifted.root shifted.cpl shifted.pk
  refine ⟨?_, ServicePlatformShimMark.written walked t 0x200039⟩
  refine c.path.append (n := 1) (.cons ?_ .done)
  rw [shifted.code (op := .call 23) (n := 5) (by decide) (by decide) rfl, act, shifted.sp]
  simp only [guard, show 8 ≤ 0x205000 by decide, ↓reduceIte, pure, Option.bind_eq_bind,
    Option.bind_some, show 0x205000 - 8 = 0x204ff8 by decide,
    show 0x200034 + 5 = 0x200039 by decide, push]
  rfl

-- Keep the original unfolding for ABI proofs that simplify only `target`.
def target (x : XSt) (m : Bytes) :=
  ServicePlatformFirstData.replace ((args x).set RSP 0x204ff8)
    (ServicePlatformShimStack.post m .a 0x200039)

theorem setup {x m} (h : Live x m) : Chain m 0x20002b x 0x200034 (args x) 2 :=
  setup_at .a h

theorem call {x m} (h : Live x m) :
    Path 0x20002b x m 0x200050 (target x m) (ServicePlatformShimStack.post m .a 0x200039) 3 ∧
    Tables (ServicePlatformShimStack.post m .a 0x200039) :=
  call_at .a h

#print axioms setup_at
#print axioms call_at
#print axioms call
end FormLang.Architecture.ServicePlatformShimCall
