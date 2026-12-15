import FormLang.Architecture.ServicePlatformUserFetch

namespace FormLang.Architecture.ServicePlatformRejoinFetch
open BootByteWalk Sys.KBootPages Backend.X64 ServicePlatformUserTables ServicePlatformFirstResume
open ServicePlatformUserTextWalk renaming post → textPost
open ServicePlatformUserFetch (read read_text)

def post (m : Bytes) (t : Tenant) : Bytes :=
  textPost (textPost (textPost (textPost m t) t) t) t

/-- Fetch the four-byte instruction window without executing the decoded operation. -/
def fetch (o : Output) : Option (Guest.Shim.Op × Nat × Bytes) := do
  guard (Sys.X86Trap.cpl o.user == 3)
  let (a, m₁) ← read o.cpu.m.cr3 o.user.rip o.ram
  let (b, m₂) ← read o.cpu.m.cr3 (o.user.rip + 1) m₁
  let (c, m₃) ← read o.cpu.m.cr3 (o.user.rip + 2) m₂
  let (d, m₄) ← read o.cpu.m.cr3 (o.user.rip + 3) m₃
  let (op, len) ← Guest.Shim.decode [a.toNat, b.toNat, c.toNat, d.toNat]
  return (op, len, m₄)

private theorem window {m : Bytes} (shim : ServiceLoader.block m 0x200000 80 = Guest.Shim.expected) :
    Guest.Shim.decode [(m 0x200002).toNat, (m (0x200002 + 1)).toNat,
      (m (0x200002 + 2)).toNat, (m (0x200002 + 3)).toNat] = some (.load 7 0, 4) := by
  have eq := congrArg (fun l : List UInt8 => Guest.Shim.decode (((l.drop 2).take 4).map UInt8.toNat)) shim
  rw [ServiceLoader.block, List.ofFn_succ, List.ofFn_succ, List.ofFn_succ,
    List.ofFn_succ, List.ofFn_succ, List.ofFn_succ] at eq
  exact eq.trans (by rfl)

theorem instruction {o : Output} (t : Tenant)
    (rootEq : o.cpu.m.cr3 = root t * 4096) (cpl : Sys.X86Trap.cpl o.user = 3)
    (pc : o.user.rip = 0x200002)
    (shim : ServiceLoader.block o.ram 0x200000 80 = Guest.Shim.expected)
    (h : Tables o.ram) :
    fetch o = some (.load 7 0, 4, post o.ram t) ∧ Tables (post o.ram t) := by
  obtain ⟨a, ha⟩ := read_text h t 0x200002 (by decide) (by decide)
  obtain ⟨b, hb⟩ := read_text ha t (0x200002 + 1) (by decide) (by decide)
  obtain ⟨c, hc⟩ := read_text hb t (0x200002 + 2) (by decide) (by decide)
  obtain ⟨d, hd⟩ := read_text hc t (0x200002 + 3) (by decide) (by decide)
  simp only [ServicePlatformUserTextWalk.text _ _ (0x200002 + 1) (by decide),
    ServicePlatformUserTextWalk.text _ _ (0x200002 + 2) (by decide),
    ServicePlatformUserTextWalk.text _ _ (0x200002 + 3) (by decide)] at b c d
  refine ⟨?_, hd⟩
  simp only [fetch, cpl, beq_self_eq_true, guard, ↓reduceIte, pure, Option.bind_eq_bind,
    Option.bind_some, rootEq, pc, a, b, c, d, window shim, post]

#print axioms instruction
end FormLang.Architecture.ServicePlatformRejoinFetch
