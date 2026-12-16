import FormLang.Architecture.ServiceResidentEnrollRow
import FormLang.Architecture.ServiceResidentEnrollStage

namespace FormLang.Architecture.ServiceResidentWitnessElf.Enroll
open Backend.X64 Sys.KResident
open ServicePilotWirePoll (Status)

private theorem Active.point {x p c} (a : Active x p c) (addr : Nat) :
    Active x p {c with r8 := addr} :=
  ⟨⟨⟨a.rbx,a.r12,a.r13,a.r14,a.r15⟩,a.sp,a.mem,a.text⟩,a.saved⟩

/-- Both transmissions read the live resident image and preserve the account store. -/
theorem Active.send {x p c} (a : Active x p c) {n : Nat} (word : c.base.m.mem 0x11b408 = n) :
    Segment x p c 0x11e31b (Traffic.send (marker ++ putLE 8 n)) 80 0x11e3f4
      (fun u => Active x p u ∧ u.base = c.base ∧ u.si = c.si) := by
  have size : marker.length = 5 := by rw [← a.text.data]; simp [ServiceLoader.block]
  have ready := (a.point 0x1007c8).segment (q := .ready) (bs := marker) (by decide)
    (by intro h; rw [h] at size; contradiction)
    (by rw [size]; exact ⟨Nat.le_refl _,rfl⟩)
    (by intro _; rw [size]; exact a.text.data)
  rw [size] at ready
  rw [Traffic.send, List.map_append]
  refine Segment.then (m := 49) (ready.pre (banner a.text) rfl rfl) ?_
  rintro u ⟨live,eq⟩
  rw [tx_copies .ready rfl] at eq
  subst u
  have len := putLE_length 8 n
  have nonce := (live.point 0x11b408).segment (q := .echo) (bs := putLE 8 n) (by decide)
    (by intro h; rw [h] at len; contradiction)
    (by rw [len]; exact ⟨Nat.le_refl _,rfl⟩)
    (by intro _; rw [len]; exact echo_word word)
  rw [len] at nonce
  apply (nonce.pre (echo live.text) rfl rfl).map
  rintro v ⟨last,h⟩
  rw [tx_copies .echo rfl] at h
  subst v
  exact ⟨last,rfl,rfl⟩

#print axioms Active.send

end FormLang.Architecture.ServiceResidentWitnessElf.Enroll
