import FormLang.Architecture.ServiceResidentPacked
import FormLang.Architecture.ServiceResidentAdmission
import FormLang.Sys.KResidentHistory

/-! The submission array is indexed by owner. Pending rows can be read in
any order, but all owners not listed have a fully zeroed record. Peer
preservation is byte-precise even across shared boundary words. -/
namespace FormLang.Architecture.ServiceResidentWitnessElf.Intake
open Backend.X64 Sys.KServiceSession Sys.KResident
open Scrub.Low (byte)
open ServiceResidentPacked (place placed clear cleared)

def Empty (x : XSt) (i : Nat) :=
  ∀ d, d < 271 → byte x (Admission.start i + d) = 0

structure Pending (x : XSt) (fs : List Frame) : Prop where
  rows : ∀ f ∈ fs, Admission.Row x f
  nodup : (fs.map Frame.owner).Nodup
  empty : ∀ i, i < 16 → i ∉ fs.map Frame.owner → Empty x i

variable {x y : XSt} {i : Nat} {f : Frame} {fs gs : List Frame}

private theorem read_iff {a : Nat} {bs : Bytes} :
    Admission.read x a bs.length = bs ↔ ∀ d (hd : d < bs.length), byte x (a+d) = bs[d].toNat := by
  constructor
  · intro eq d hd
    have atByte := Admission.read_byte x a bs.length d hd
    rw [eq, getElem?_pos bs d hd] at atByte
    rw [Option.some.inj atByte, Admission.octet_nat]
  · intro bytes
    apply List.ext_getElem (Admission.read_length _ _ _)
    intro d hd hb
    have atByte := Admission.read_byte x a bs.length d hb
    rw [getElem?_pos (Admission.read x a bs.length) d hd] at atByte
    rw [Option.some.inj atByte]
    exact UInt8.toNat_inj.mp ((Admission.octet_nat _ _).trans (bytes d hb))

private theorem row_keep (row : Admission.Row x f)
    (same : ∀ d, d < 271 → byte y (Admission.start f.owner + d) =
      byte x (Admission.start f.owner + d)) : Admission.Row y f := by
  refine ⟨row.owner, row.size, (same 0 (by decide)).trans row.tag, ?_, read_iff.mpr ?_⟩
  · rw [same 1 (by decide), same 2 (by decide), row.count]
  · intro d hd
    have size := row.size
    rw [Nat.add_assoc, same (3+d) (by omega), ← Nat.add_assoc]
    exact read_iff.mp row.payload d hd

private theorem Empty.keep (e : Empty x i)
    (same : ∀ d, d < 271 → byte y (Admission.start i + d) = byte x (Admission.start i + d)) :
    Empty y i := fun d hd => (same d hd).trans (e d hd)

theorem Pending.transport (p : Pending x fs)
    (frame : ∀ a, 0x11c100 ≤ a → a < 0x11d1f0 → y.m.mem a = x.m.mem a) : Pending y fs := by
  have same (j : Nat) (hj : j < 16) (d : Nat) (hd : d < 271) :
      byte y (Admission.start j + d) = byte x (Admission.start j + d) := by
    rw [byte, byte, frame _ (by unfold cell Admission.start; omega)
      (by unfold cell Admission.start; omega)]
  exact ⟨fun g hg => row_keep (p.rows g hg) (same _ (p.rows g hg).owner), p.nodup,
    fun j hj absent => (p.empty j hj absent).keep (same j hj)⟩

/-- Only the selected row is consumed. In particular, the last clear
restores the all-empty precondition for the next batch. -/
theorem Pending.pop (p : Pending x (f :: fs)) : Pending (clear x f.owner) fs := by
  have done := cleared x f.owner (p.rows f (.head _)).owner
  obtain ⟨absent, unique⟩ := List.nodup_cons.mp p.nodup
  refine ⟨?_, unique, ?_⟩
  · intro g hg
    have row := p.rows g (.tail _ hg)
    exact row_keep row (done.keep.other _ row.owner
      (fun eq => absent (List.mem_map.mpr ⟨g,hg,eq⟩)))
  · intro j hj free
    by_cases eq : j = f.owner
    · subst j; exact done.zero
    · exact (p.empty j hj (by simp [eq, free])).keep (done.keep.other j hj eq)

#print axioms Pending.transport
#print axioms Pending.pop
end FormLang.Architecture.ServiceResidentWitnessElf.Intake
