import FormLang.Architecture.ServicePlatformUserFetch

namespace FormLang.Architecture.ServicePlatformPeerFetch
open Backend.X64 BootByteWalk Sys.KBootPages ServicePlatformUserTables ServicePlatformUserFetch
open ServicePlatformUserTextWalk renaming post → textPost

theorem off (m : Bytes) (t : Tenant) (a : Nat)
    (outside : a < root t * 4096 ∨ root t * 4096 + 16384 ≤ a) : textPost m t a = m a := by
  simp only [textPost,access,mark,ite_eq_right (show a ≠ root t * 4096 + 12288 by omega),
    ite_eq_right (show a ≠ root t * 4096 + 8192 + 8 by omega),
    ite_eq_right (show a ≠ root t * 4096 + 4096 by omega),ite_eq_right (show a ≠ root t * 4096 by omega)]

private theorem shortDecode {l : List Nat} (h : Guest.Shim.decode l = some (.int 128,2)) :
    Guest.Shim.decode (l.take 2) = some (.int 128,2) := by
  unfold Guest.Shim.decode at h
  split at h <;> simp at h <;> subst_vars <;> rfl

theorem instruction {o : ServicePlatformFirstResume.Output} (t : Tenant)
    (rootEq : o.cpu.m.cr3 = root t * 4096) (cpl : Sys.X86Trap.cpl o.user = 3)
    (pc : o.user.rip = 0x200000)
    (shim : Guest.Shim.fetch (ServiceLoader.block o.ram 0x200000 80) o.user.rip = some (.int 128,2))
    (h : Tables o.ram) :
    let z := textPost (textPost o.ram t) t
    fetch o = some (.int 128,2,z) ∧ Tables z := by
  obtain ⟨a,ha⟩ := read_text h t 0x200000 (by decide) (by decide)
  obtain ⟨b,hb⟩ := read_text ha t (0x200000+1) (by decide) (by decide)
  rw [ServicePlatformUserTextWalk.text _ _ _ (by decide)] at b
  have s := shim
  rw [pc,Guest.Shim.fetch,ite_eq_right (by decide),Nat.sub_self,List.drop_zero] at s
  have d := shortDecode s
  rw [ServiceLoader.block,List.ofFn_succ,List.ofFn_succ] at d
  change Guest.Shim.decode [(o.ram 0x200000).toNat,(o.ram (0x200000+1)).toNat] = _ at d
  refine ⟨?_,hb⟩
  simp only [fetch,cpl,beq_self_eq_true,guard,↓reduceIte,pure,Option.bind_eq_bind,
    Option.bind_some,rootEq,pc,a,b,d]

#print axioms off
#print axioms instruction
end FormLang.Architecture.ServicePlatformPeerFetch
