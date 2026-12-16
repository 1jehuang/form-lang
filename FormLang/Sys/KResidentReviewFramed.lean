import FormLang.Sys.KResidentReviewAccepted

/-! Exact byte prefixes for approved reviews, without assumptions about transport. -/
namespace FormLang.Sys.KResident.Review

open KService KServiceSession

def Exchange.wire (a : Exchange) :=
  Stream.frame a.data ++ Stream.frame a.retained ++ Stream.frame a.rows

def Reads : List Exchange → Bytes → Bytes → Prop
  | [], wire, tail => wire = tail
  | a :: rest, wire, tail => ∃ p q r,
      Stream.message? Stream.batchLimit wire = some (a.data,p) ∧
      Stream.message? Stream.batchLimit p = some (a.retained,q) ∧
      Stream.message? Review.limit q = some (a.rows,r) ∧ Reads rest r tail

theorem Approved.framed {h s m as_ u n} (ok : Approved h s m as_ u n) (wire tail : Bytes) :
    Reads as_ wire tail ↔ wire = as_.flatMap Exchange.wire ++ tail := by
  induction ok generalizing wire with
  | nil => simp [Reads]
  | @cons s m a t next rest u n turn settled more ih =>
    obtain ⟨_,_,_,_,copy,_,rows,_⟩ := round turn settled
    have data := Stream.step?_bounded turn
    have retained : a.retained.length ≤ Stream.batchLimit := by rw [copy]; exact data
    have rowBound : a.rows.length ≤ Review.limit := bounded rows
    simp only [Reads, Stream.message?_iff (limit := Stream.batchLimit) (by decide),
      Stream.message?_iff (limit := Review.limit) (by decide), data, retained, rowBound,
      true_and, ih, List.flatMap_cons, Exchange.wire, List.append_assoc]
    constructor
    · rintro ⟨p,q,r,rfl,rfl,rfl,rfl⟩
      rfl
    · intro eq
      exact ⟨_,_,_,eq,rfl,rfl,rfl⟩

theorem framed {hdr initial h m as_ u n} (start : start? hdr initial = some (h,m))
    (ok : Approved h h.start m as_ u n) (wire tail : Bytes) :
    (∃ p q, Stream.message? Stream.headerLimit wire = some (hdr,p) ∧
      Stream.message? Review.limit p = some (initial,q) ∧ Reads as_ q tail) ↔
    wire = Stream.frame hdr ++ Stream.frame initial ++ as_.flatMap Exchange.wire ++ tail := by
  obtain ⟨valid,body,rows,_⟩ := start_iff.mp start
  have header := Stream.header?_bounded (Stream.header?_iff.mpr ⟨valid,body⟩)
  have rowBound : initial.length ≤ Review.limit := bounded rows
  simp only [Stream.message?_iff (limit := Stream.headerLimit) (by decide),
    Stream.message?_iff (limit := Review.limit) (by decide), header, rowBound, true_and,
    ok.framed, List.append_assoc]
  constructor
  · rintro ⟨p,q,rfl,rfl,rfl⟩
    rfl
  · intro eq
    exact ⟨_,_,eq,rfl,rfl⟩

#print axioms Exchange.wire
#print axioms Reads
#print axioms Approved.framed
#print axioms framed
end FormLang.Sys.KResident.Review
