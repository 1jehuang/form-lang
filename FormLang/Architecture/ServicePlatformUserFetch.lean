import FormLang.Architecture.ServicePlatformUserTables
import FormLang.Architecture.ServicePlatformUserTextWalk
import FormLang.Architecture.ServicePlatformFirstEntry

namespace FormLang.Architecture.ServicePlatformUserFetch
open BootByteWalk Sys.KBootPages Backend.X64 ServicePlatformUserTables ServicePlatformUserTextWalk
open ServicePlatformUserTextWalk renaming post → textPost

def read (cr3 v : Nat) (m : Bytes) : Option (UInt8 × Bytes) := do
  let (some L, _, n) := walkBytes v 3 cr3 true true false m | none
  guard (!L.nx && L.u)
  return (n (L.frame + v % 4096), n)

theorem read_text {m : Bytes} (h : Tables m) (t : Tenant) (v : Nat)
    (lo : 0x200000 ≤ v) (hi : v < 0x201000) :
    read (root t * 4096) v m = some (m v, textPost m t) ∧ Tables (textPost m t) := by
  have w := ServicePlatformUserTextWalk.walk t v lo hi (h t)
  have next := h.walk v t
  rw [w] at next
  refine ⟨?_, next⟩
  rw [read,w]
  change some (textPost m t (0x200000 + v % 4096), textPost m t) = _
  rw [show 0x200000 + v % 4096 = v by omega, text m t v lo]

/-- Only a two-byte window, with a new walk for each byte. -/
def fetch (o : ServicePlatformFirstResume.Output) : Option (Guest.Shim.Op × Nat × Bytes) := do
  guard (Sys.X86Trap.cpl o.user == 3)
  let (a, n) ← read o.cpu.m.cr3 o.user.rip o.ram
  let (b, z) ← read o.cpu.m.cr3 (o.user.rip + 1) n
  let (op, len) ← Guest.Shim.decode [a.toNat, b.toNat]
  return (op, len, z)

private theorem shortDecode {l : List Nat} (h : Guest.Shim.decode l = some (.int 128,2)) :
    Guest.Shim.decode (l.take 2) = some (.int 128,2) := by
  unfold Guest.Shim.decode at h
  split at h <;> simp at h <;> subst_vars <;> rfl

theorem first {t x m scratch o} (r : ServicePlatformFirstEntry.Returned t x m scratch o)
    (h : Tables o.ram) :
    let z := textPost (textPost o.ram .a) .a
    fetch o = some (.int 128,2,z) ∧ Tables z := by
  obtain ⟨a,ha⟩ := read_text h .a 0x200000 (by decide) (by decide)
  obtain ⟨b,hb⟩ := read_text ha .a (0x200000+1) (by decide) (by decide)
  rw [text _ _ _ (by decide)] at b
  have s := r.shim
  rw [r.first.pc,Guest.Shim.fetch,ite_eq_right (by decide),Nat.sub_self,List.drop_zero] at s
  have d := shortDecode s
  rw [ServiceLoader.block,List.ofFn_succ,List.ofFn_succ] at d
  change Guest.Shim.decode [(o.ram 0x200000).toNat,(o.ram (0x200000+1)).toNat] = _ at d
  have rootEq : o.cpu.m.cr3 = root .a * 4096 := r.switched.root
  refine ⟨?_,hb⟩
  simp only [fetch,r.first.user,beq_self_eq_true,guard,↓reduceIte,pure,Option.bind_eq_bind,
    Option.bind_some,rootEq,r.first.pc,a,b,d]

#print axioms first
end FormLang.Architecture.ServicePlatformUserFetch
