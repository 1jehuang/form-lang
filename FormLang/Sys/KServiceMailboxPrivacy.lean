import FormLang.Sys.KServiceMailbox

/-!
# Committed mailbox observations

The log is a logical trace, not additional retained device state. Only an
owner's committed frames and decoded reply payloads enter its projection.
Scheduling can leak: peer contention and shared capacity can change which
frames commit by a given cut. Offer and release success, readiness, timing,
correlation counters and repeated reads are not covered by this view.
-/
namespace FormLang.Sys.KServiceMailbox
open KService KServiceABI KServiceSession

private def commit? (d : Device) : Event → Option (Frame × Response)
  | .poll => do
    let (i,p,_) ← advance d.words (inbox d)
    let bytes ← mail (inbox d) i
    let r ← decode p
    return (⟨i.toNat,bytes⟩,r)
  | _ => none

/-- Log each successful poll exactly once, including rejected frames. Overflow
uses the ABI's empty packet convention. Acknowledgements never erase entries. -/
def committed (d : Device) : List Event → List (Frame × Response)
  | [] => []
  | e :: es => (commit? d e).toList ++ committed (act d e) es

def committedFrames (d : Device) (es : List Event) := (committed d es).map Prod.fst

def committedReceipts (d : Device) (es : List Event) :=
  (committed d es).map fun p => (p.1.owner,p.2)

private theorem words_put (d i v) : (put d i v).words = d.words := by cases i <;> rfl

/-- The concrete log, with the actual final retained words, witnesses ABI history. -/
theorem committed_history (d : Device) (es : List Event) :
    History d.words (committedFrames d es) (committedReceipts d es) (es.foldl act d).words := by
  unfold committedFrames committedReceipts
  induction es generalizing d with
  | nil => exact .nil _
  | cons e es ih =>
    have tail := ih (act d e)
    rw [List.foldl_cons, committed]
    cases e with
    | offer i x =>
      have eq : (act d (.offer i x)).words = d.words := by
        cases h : slot d i <;> simp [act,submit,h,words_put]
      rw [eq] at tail
      exact tail
    | release i n =>
      have eq : (act d (.release i n)).words = d.words := by
        cases h : read d i with
        | none => simp [act,ack,h]
        | some v => by_cases a : n = v.1 <;> simp [act,ack,h,a,words_put]
      rw [eq] at tail
      exact tail
    | poll =>
      cases ok : advance d.words (inbox d) with
      | none =>
        have eq : act d .poll = d := by simp [act,service,ok]
        simpa [commit?,ok,eq] using tail
      | some v =>
        obtain ⟨i,p,t⟩ := v
        obtain ⟨_,_,src⟩ := source ok
        obtain ⟨_,receipt,_⟩ := exact_step ok
        have eq : (act d .poll).words = t := by simp [act,service,ok,words_put]
        rw [eq] at tail
        simpa [commit?,ok,src,receipt] using History.cons ok src receipt tail

/-- Arbitrary independent event prefixes, not necessarily of equal lengths.
Equality is required on actual committed owner frames, not merely offers. -/
theorem committed_noninterference {i : Nat} {d e : Device} {xs ys : List Event}
    (account : (unpack d.words).state.bank i = (unpack e.words).state.bank i)
    (visible : (committedFrames d xs).filter (fun f => i == f.owner) =
      (committedFrames e ys).filter (fun f => i == f.owner)) :
    view i (committedReceipts d xs) (unpack (xs.foldl act d).words).state.bank =
    view i (committedReceipts e ys) (unpack (ys.foldl act e).words).state.bank :=
  KServiceSession.noninterference (committed_history d xs).refines.1
    (committed_history e ys).refines.1 account visible

end FormLang.Sys.KServiceMailbox
