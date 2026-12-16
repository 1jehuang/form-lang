import FormLang.Architecture.ServiceResidentRestartBind
import FormLang.Sys.KResidentReviewFramed

namespace FormLang.Architecture.ServiceResident.Grant.Restart
open Sys.KResident Sys.KResident.Review
open Sys.KService (Account Request Response)
open Sys.KServiceSession (Frame)
open Sys.KServiceRecovery (Job price)
open Sys.KResident.Rate (Snapshot Record)

private def exchanges? : Nat → Bytes → Option (List Exchange)
  | 0, wire => if wire = [] then some [] else none
  | count + 1, wire => do
    let (body,p) ← Stream.message? Stream.batchLimit wire
    let (copy,q) ← Stream.message? Stream.batchLimit p
    let (rows,r) ← Stream.message? Review.limit q
    let rest ← exchanges? count r
    some (⟨body,copy,rows⟩ :: rest)

private theorem exchanges_iff (count : Nat) (wire : Bytes) (xs : List Exchange) :
    exchanges? count wire = some xs ↔ count = xs.length ∧ Reads xs wire [] := by
  induction count generalizing wire xs with
  | zero => cases xs <;> simp [exchanges?, Reads]
  | succ count ih =>
    cases xs with
    | nil => simp [exchanges?, Option.bind_eq_some_iff]
    | cons a rest =>
      cases a
      simp only [exchanges?, bind, Option.bind_eq_some_iff, Prod.exists, Option.some.injEq,
        List.cons.injEq, Exchange.mk.injEq, List.length_cons, Nat.succ.injEq, Reads]
      constructor
      · rintro ⟨_,p,h,_,q,i,_,r,j,ys,k,⟨rfl,rfl,rfl⟩,rfl⟩
        obtain ⟨len,more⟩ := (ih _ _).mp k
        exact ⟨len,p,q,r,h,i,j,more⟩
      · rintro ⟨len,p,q,r,h,i,j,more⟩
        exact ⟨_,p,h,_,q,i,_,r,j,_,(ih _ _).mpr ⟨len,more⟩,⟨rfl,rfl,rfl⟩,rfl⟩

/-- Parse only the private projected history. The slot is supplied externally,
not authenticated by the wire. Neither guest output nor STOP is a frame here. -/
def visit? (slot count : Nat) (wire : Bytes) : Option Visit := do
  let (header,p) ← Stream.message? Stream.headerLimit wire
  let (initial,q) ← Stream.message? Review.limit p
  let turns ← exchanges? count q
  some ⟨slot,header,initial,turns⟩

theorem visit_iff {b : Visit} {a z} (ok : b.run a = some z) (slot count : Nat) (wire : Bytes) :
    visit? slot count wire = some b ↔ slot = b.slot ∧ count = b.turns.length ∧
      wire = Stream.frame b.header ++ Stream.frame b.initial ++ b.turns.flatMap Exchange.wire := by
  cases b with
  | mk s hdr initial turns =>
    obtain ⟨_,_,_,_,start,_,approved,_⟩ := Visit.run_iff.mp ok
    have exactWire := Review.framed start approved wire []
    rw [List.append_nil] at exactWire
    rw [← exactWire]
    simp only [visit?, bind, Option.bind_eq_some_iff, Prod.exists, Option.some.injEq, Visit.mk.injEq]
    constructor
    · rintro ⟨_,p,h,_,q,i,_,k,rfl,rfl,rfl,rfl⟩
      obtain ⟨len,more⟩ := (exchanges_iff _ _ _).mp k
      exact ⟨rfl,len,p,q,h,i,more⟩
    · rintro ⟨eq,len,p,q,h,i,more⟩
      exact ⟨_,p,h,_,q,i,_,(exchanges_iff _ _ _).mpr ⟨len,more⟩,eq,rfl,rfl,rfl⟩

#print axioms visit_iff
end FormLang.Architecture.ServiceResident.Grant.Restart
