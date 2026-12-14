import FormLang.Architecture.ServicePilotIretLink

/-! The runtime store of tenant A's record pointer.

`ServicePilotEarlyPath.Pre.ptr` assumes `[0x101128] = token false` because the
cold image holds 0 there. This file shows that the checked supervisor path
(`ServicePilotIretLink.supervisorPath`) is the writer: the decoded
`MOV [0x101128], RAX` stores the publish immediate, which is `token false`, and
the following decoded `MOV [0x1010c4], RSP` does not overwrite it.

Main results:
* `rawAfter`: the byte memory after both decoded supervisor stores.
* `rawAfter_token`: `rawAfter b raw 0x101128 = token false` for every accepted
  image with checked enter code and every prior memory.
* `rawAfter_other`: every other address except `0x1010c4` is unchanged.

Still open: preservation of `0x101128` from the IRET to the next handler entry
(user execution and fault delivery), and the identification of this byte map
with `XSt.m.mem` used by `ServicePilotEarlyPath`. -/
namespace FormLang.Architecture.ServicePilotTokenStore
open X86 ServicePilotIretLink Backend.X64
open BootPair (token)

/-- Memory after the two decoded stores of the supervisor path. -/
def rawAfter (b : ByteArray) (raw : Nat → Nat) : Nat → Nat :=
  let c := resumeAt b
  let rax := ServicePilotEnter.imm (ServicePilotEnter.code b) 0x4fd
  let raw1 := upd raw (Sys.KBootPages.le c 4 4) rax
  upd raw1 (Sys.KBootPages.le c 26 4) (rax + Sys.KBootPages.le c 18 4)

theorem rawAfter_token {b : ByteArray} (cert : PairedImage.accept b = true)
    (ok : ServicePilotEnter.check b) (raw : Nat → Nat) :
    rawAfter b raw 0x101128 = token false := by
  obtain ⟨-,rax,-,-,-,st,-,-,-,-,-,tss,-⟩ := sites cert ok
  simp only [rawAfter, rax, st, tss, upd]
  simp

theorem rawAfter_other {b : ByteArray} (cert : PairedImage.accept b = true)
    (ok : ServicePilotEnter.check b) (raw : Nat → Nat) (a : Nat)
    (h1 : a ≠ 0x101128) (h2 : a ≠ 0x1010c4) : rawAfter b raw a = raw a := by
  obtain ⟨-,-,-,-,-,st,-,-,-,-,-,tss,-⟩ := sites cert ok
  simp only [rawAfter, st, tss, upd, h1, h2, ite_false]

/-- No user walk of either tenant root reaches any byte of the token word, so
guest execution under the checked tables cannot store to `0x101128`. -/
theorem no_user_walk_token {b : ByteArray} (h : Sys.KBootPages.check b)
    (t : Sys.KBootPages.Tenant) (k : Sys.KBootPages.Access) (v d : Nat) (hd : d < 8) :
    ¬ Sys.KBootPages.Walk b (Sys.KBootPages.root t) k v (0x101128 + d) := by
  intro w
  rcases Sys.KBootPages.confinement h t k v _ w with c | p
  · omega
  · cases t <;> simp [Sys.KBootPages.privateByte, Sys.KBootPages.root] at p <;> omega

end FormLang.Architecture.ServicePilotTokenStore
