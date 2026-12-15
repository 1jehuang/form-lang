import FormLang.Architecture.ServicePilotSession
import FormLang.Architecture.ServicePilotCutBytes

/-! The unconsumed input after a strict cut of a parsed session still
includes the last echo, even if the interrupted operation is a write. -/
namespace FormLang.Architecture.ServicePilotCutInput
open Sys.KService (Response)
open Sys.KServiceABI (Words)
open Sys.KServiceWindow (Packet Window)
open ServicePilotWireWindow (Dialog Bytes traffic)
open ServicePilotWirePoll (ByteOp ops bytes hello)
open ServicePilotCutBytes (rxBytes rx_ops)
open ServicePilotSession (parsed plan)

variable {ps : List Packet} {bs : Bytes} {d : Dialog}
  {moved tail : List ByteOp} {bad : ByteOp}

/-- Every nonempty window ends with an echo read. In particular, the
untransferred suffix still contains an RX even if its first byte is TX. -/
private theorem lastEcho {w u : Words} {rs : List (Nat × Response)}
    (win : Window w ps rs u) (pos : ps ≠ []) (a : Nat) :
    ∃ b, (ops (traffic a ps rs)).getLast? = some (false,b) := by
  induction win generalizing a with
  | nil => contradiction
  | @cons w p r t ps rs u _ _ more ih =>
    rw [traffic]
    simp only [ops,List.flatMap_cons,List.getLast?_append]
    by_cases h : ps = []
    · subst ps
      cases more
      exact ⟨(a-1).toUInt8,rfl⟩
    · obtain ⟨b,e⟩ := ih h (a-1)
      unfold ops at e
      rw [e]
      exact ⟨b,rfl⟩

structure Remainder (bs : Bytes) (d : Dialog) (moved : List ByteOp) (bad : ByteOp)
    (tail : List ByteOp) : Prop where
  front : rxBytes moved <+: bs
  exact : bs.drop (rxBytes moved).length = rxBytes (bad :: tail) ++ d.unread
  pending : ∃ b rest, rxBytes (bad :: tail) = b :: rest ∧
    bs.drop (rxBytes moved).length = b :: (rest ++ d.unread) ∧ (bad.1 = false → b = bad.2)
  tx : bad.1 = true → bs.drop (rxBytes moved).length = rxBytes tail ++ d.unread
  rx : bad.1 = false → bs.drop (rxBytes moved).length = bad.2 :: (rxBytes tail ++ d.unread)

/-- The planned peer input still pending at a failure precedes the parser's
unread suffix. No byte from a failed operation is counted as received. -/
theorem recover (p : parsed ps bs d) (eq : plan d = moved ++ bad :: tail) :
    Remainder bs d moved bad tail := by
  obtain ⟨_,ex⟩ := ServicePilotBootWindow.exchange p.1
  have all : bs = rxBytes (plan d) ++ d.unread := by
    rw [plan,rx_ops,p.2.2.2,p.2.2.1,← (ServicePilotWireCut.released ex.window 6 []).1]
    rfl
  rw [eq,rxBytes,List.filterMap_append,List.append_assoc] at all
  have drop : bs.drop (rxBytes moved).length = rxBytes (bad :: tail) ++ d.unread := by
    rw [all]; exact List.drop_left
  refine ⟨⟨_,all.symm⟩,drop,?_,?_,?_⟩
  · obtain ⟨b,last⟩ := lastEcho ex.window (by have := p.1; intro h; simp [h] at this) 6
    have endPlan : (plan d).getLast? = some (false,b) := by
      rw [plan,p.2.2.2,ops,List.flatMap_cons,List.getLast?_append]
      unfold ops at last
      rw [last]; rfl
    rw [eq,List.getLast?_append,List.getLast?_cons] at endPlan
    have endTail : (bad :: tail).getLast? = some (false,b) := by
      rw [List.getLast?_cons]; exact endPlan
    obtain ⟨ys,hy⟩ := List.getLast?_eq_some_iff.mp endTail
    have mem : b ∈ rxBytes (bad :: tail) := by
      rw [rxBytes,List.mem_filterMap]
      exact ⟨(false,b),by rw [hy]; simp,rfl⟩
    cases h : rxBytes (bad :: tail) with
    | nil => rw [h] at mem; contradiction
    | cons x xs =>
      refine ⟨x,xs,rfl,by rw [drop,h]; rfl,?_⟩
      intro dir
      simp [rxBytes,dir] at h
      exact h.1.symm
  · intro dir; rw [drop]; simp [rxBytes,dir]
  · intro dir; rw [drop]; simp [rxBytes,dir]

end FormLang.Architecture.ServicePilotCutInput
