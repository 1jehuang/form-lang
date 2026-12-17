import FormLang.Architecture.ServiceResidentReclaimPath

namespace FormLang.Architecture.ServiceResidentWitnessElf.Reclaim
open Backend.X64
open Dispatch.Low (Hit Stable touch)
open Gate (S)
open Packet (Code)
open ServiceResidentReset (address Stack Warm Written Scan Ready AtRet Clean)
open ServicePlatformInitPC (rip)

private theorem byteTarget {s : S} {i : XInstr} {k pc : Nat}
    (h : Guest.Fetch.byteNext ((s.pc : Int) + k) s.cpu i = some (pc : Int)) :
    target s i k = some pc := by
  unfold target
  split
  · simp [Guest.Fetch.byteNext] at h
  · rw [h]; rfl

private theorem execRel (i : XInstr) (r : Int) (t : XSt) :
    exec1 (withRel r i) t = exec1 i t := by
  cases i <;> rfl

/-- A live non-return reset instruction advances both byte PC and CPU state. -/
theorem effect {p q : Int} {t : XSt} {i}
    (d : ServicePlatformInitDecode.Instruction (Prime.image t.m.mem) 0x1006c0 Scrub.reset p i)
    (go : next i p t = some q)
    (head : bodyFetch ⟨rip 0x1006c0 Scrub.reset p,t⟩ =
      some (withRel (relAt Scrub.reset p.toNat i) i,blen i)) :
    advance ⟨rip 0x1006c0 Scrub.reset p,t⟩ = some ⟨rip 0x1006c0 Scrub.reset q,exec1 i t⟩ := by
  have upper := d.bounds.2
  rw [Scrub.reset_decoded.2.2.1] at upper
  have size := d.size
  have lt : rip 0x1006c0 Scrub.reset p < 0x100724 := by omega
  have dest := byteTarget (s := ⟨rip 0x1006c0 Scrub.reset p,t⟩) (d.successor go)
  rw [advance, ite_eq_left ⟨d.bounds.1,lt⟩]
  simp only [bodyStep, head, Option.bind_eq_bind, Option.bind_some, dest, execRel]

#print axioms effect

end FormLang.Architecture.ServiceResidentWitnessElf.Reclaim
