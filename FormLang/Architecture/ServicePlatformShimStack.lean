import FormLang.Architecture.ServicePlatformUserTables
import FormLang.Architecture.ServicePlatformUserTextWalk
import FormLang.Backend.X64GuestShim

namespace FormLang.Architecture.ServicePlatformShimStack
open Backend.X64 BootByteWalk Sys.KBootPages ServicePlatformUserTables
open ServicePlatformUserTextWalk (postAt private_walk)

def tagged (m : Bytes) (t : Tenant) :=
  dirty (postAt m t 4) (root t*4096+12288+8*4)

def post (m : Bytes) (t : Tenant) (ra : Nat) :=
  ServicePlatformFirstWrites.put (tagged m t) (Guest.Shim.slotPA t) ra

/-- Fresh user translation for an aligned, single-page CALL store. -/
def push (x : X86.MSt) (v ra : Nat) (m : Bytes) : Option Bytes := do
  guard (x.cpl = 3)
  guard (v % 8 = 0)
  let (leaf, _, walked) := walkBytes v 3 x.cr3 true true false m
  let L ← leaf
  guard (X86.allowed x true L.w L.u L.pk)
  return ServicePlatformFirstWrites.put (dirty walked L.addr) (L.frame + v%4096) ra

theorem write {m : Bytes} {x : X86.MSt} (h : Tables m) (t : Tenant) (ra : Nat)
    (rootEq : x.cr3 = root t * 4096) (user : x.cpl = 3) (pk : x.pkru = 0) :
    push x 0x204ff8 ra m = some (post m t ra) ∧ Tables (postAt m t 4) := by
  have walk := private_walk t 4 0x204ff8 (.inr rfl) (by decide) (by decide) (h t)
  have tables := h.walk 0x204ff8 t
  rw [walk] at tables
  refine ⟨?_, tables⟩
  have ok : X86.allowed x true true true 0 = true := by simp [X86.allowed, user, pk]
  simp [push, user, rootEq, walk, ok, guard]
  rfl

theorem off (m : Bytes) (t : Tenant) (ra a : Nat)
    (outside : a < root t*4096 ∨ root t*4096+16384 ≤ a)
    (sep : a < Guest.Shim.slotPA t ∨ Guest.Shim.slotPA t + 8 ≤ a) :
    post m t ra a = m a := by
  rw [post, ServicePlatformFirstWrites.off _ _ _ _ sep]
  simp only [tagged, dirty, postAt, access, mark, ite_eq_right (show a ≠ root t*4096+12288+8*4 by omega),
    ite_eq_right (show a ≠ root t*4096+8192+8 by omega),
    ite_eq_right (show a ≠ root t*4096+4096 by omega), ite_eq_right (show a ≠ root t*4096 by omega)]

theorem saved (m : Bytes) (t : Tenant) (ra : Nat) :
    word (post m t ra) (Guest.Shim.slotPA t) = ra % 2^64 :=
  ServicePlatformFirstWrites.readback _ _ _

end FormLang.Architecture.ServicePlatformShimStack
