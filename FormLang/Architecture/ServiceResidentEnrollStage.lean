import FormLang.Architecture.ServiceResidentEnrollFull
import FormLang.Architecture.ServiceResidentEnrollTaken
import FormLang.Architecture.ServiceResidentEnrollStore
import FormLang.Architecture.ServiceResidentEnrollSegment

namespace FormLang.Architecture.ServiceResidentWitnessElf.Enroll
open Backend.X64 Sys.KResident
open ServicePilotWirePoll (Status)

variable {x : XSt} {p : Prime.S} {c : Core} {bs : Bytes} {q : Field}

/-- The entire allowance for a field covers its last failed poll too. -/
theorem Field.segment (t : Text c.base.m.mem) (ne : bs ≠ []) (span : q.Span c bs.length)
    (src : q.Source c bs)
    (back : ∀ part : Bytes, part.length ≤ bs.length → Back x p (q.unwind (q.copies c part))) :
    Segment x p c q.beginAt (q.ops bs) (q.length*bs.length) q.done
      (fun v => v = q.copies c bs) := by
  intro st d i j ok ys path input
  cases ok with
  | true => exact ⟨_,passed t ne span path input src,rfl⟩
  | false =>
    have w := q.walk t bs ne span path input src (by
      intro _
      have sp := (back [] (Nat.zero_le _)).sp
      cases q <;> exact sp)
    obtain ⟨ij,_,price,read,out⟩ := short path c
    exact ⟨_,_,w,back _ (by rw [List.length_take]; exact Nat.min_le_right _ _),ij,price,read,out⟩

theorem Active.segment (a : Active x p c) (late : q ≠ .mask) (ne : bs ≠ [])
    (span : q.Span c bs.length) (src : q.Source c bs) :
    Segment x p c q.beginAt (q.ops bs) (q.length*bs.length) q.done
      (fun v => Active x p v ∧ v = q.copies c bs) := by
  have fields := Field.segment (x := x) (p := p) a.text ne span src
    fun pre le => (a.copied late span pre le).back late
  apply Segment.map fields
  intro v eq
  subst v
  exact ⟨a.copied late span bs (Nat.le_refl _),rfl⟩

#print axioms Field.segment
#print axioms Active.segment

end FormLang.Architecture.ServiceResidentWitnessElf.Enroll