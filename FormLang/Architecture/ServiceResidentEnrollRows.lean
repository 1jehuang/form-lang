import FormLang.Architecture.ServiceResidentEnrollTraverse
import FormLang.Architecture.ServiceResidentEnrollEpoch
import FormLang.Architecture.ServiceResidentEnrollFuel

namespace FormLang.Architecture.ServiceResidentWitnessElf.Enroll
open Backend.X64 Sys.KResident
open ServicePilotWirePoll (Status)

open ServiceResidentPacked (write write_append)

attribute [local irreducible] write

private theorem packed (x : XSt) (i : Nat) (b : Sys.KService.Account) :
    write (write x (0x11b800+16*i) (putLE 8 b.epoch)) (0x11b808+16*i) (putLE 8 b.fuel) =
      write x (0x11b800+16*i) (putAccount b) := by
  rw [putAccount,write_append,putLE_length,show 0x11b800+16*i+8 = 0x11b808+16*i by omega]

/-- Two linked fields of eight bytes each. Their counters start fresh;
only the first field that fails can reach the shared restore. -/
theorem each (x : XSt) (p : Prime.S) (m : Nat) : Each x p m := by
  intro i c a lt on b
  have input := (a.epoch lt b.epoch).pre (a.enabled lt on) rfl rfl
  have parts : Traffic.receive (putAccount b) =
      Traffic.receive (putLE 8 b.epoch) ++ Traffic.receive (putLE 8 b.fuel) :=
    List.map_append
  unfold Enabled
  rw [parts,show 112 = (2+57)+(49+4) by decide]
  apply input.then
  intro u prev
  have id := prev.2.1.trans (a.addr.trans prev.1.addr.symm)
  apply (prev.1.fuel lt id b.fuel).post
  intro v next
  refine ⟨{v with r9 := i+1, r10 := 0x11b808+16*(i+1)},
    fun st d j => advance next.1.text st d j i next.1.id next.1.addr lt,rfl,rfl,next.1.next,?_⟩
  change v.base = _
  rw [next.2,prev.2.2,packed]

theorem rows {x p c} {h : Header} (valid : h.Valid) (a : Row x p h.enabled 0 c) :
    Segment x p c 0x11e2ce (records h.accounts) (96+106*h.accounts.length) 0x11e31b
      (fun u => Row x p h.enabled 16 u ∧ u.base = scatter c.base h.accounts) := by
  exact traverse (each _ _ _) a valid.maskFits (by decide) (valid.ids.trans (initial _).symm)

#print axioms each
#print axioms rows

end FormLang.Architecture.ServiceResidentWitnessElf.Enroll
