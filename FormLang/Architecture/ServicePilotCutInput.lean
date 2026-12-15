import FormLang.Architecture.ServicePilotSession
import FormLang.Architecture.ServicePilotCutBytes

/-! The unconsumed input after a strict cut of a parsed session still
includes the last echo, even if the interrupted operation is a write. -/
namespace FormLang.Architecture.ServicePilotCutInput
open Sys.KService (Response)
open Sys.KServiceABI (Words)
open Sys.KServiceWindow (Window Packet)
open ServicePilotWireWindow (Bytes Dialog traffic)
open ServicePilotWirePoll (ByteOp ops bytes hello)
open ServicePilotCutBytes (rxBytes rx_ops)
open ServicePilotSession (parsed plan)

structure Remainder (bs : Bytes) (d : Dialog) (moved : List ByteOp) (bad : ByteOp)
    (tail : List ByteOp) : Prop where
  front : rxBytes moved <+: bs
  exact : bs.drop (rxBytes moved).length = rxBytes (bad :: tail) ++ d.unread
  pending : ∃ b rest, rxBytes (bad :: tail) = b :: rest ∧
    bs.drop (rxBytes moved).length = b :: (rest ++ d.unread) ∧ (bad.1 = false → b = bad.2)
  tx : bad.1 = true → bs.drop (rxBytes moved).length = rxBytes tail ++ d.unread
  rx : bad.1 = false → bs.drop (rxBytes moved).length = bad.2 :: (rxBytes tail ++ d.unread)

variable {ps : List Packet} {bs : Bytes} {d : Dialog} {moved tail : List ByteOp} {bad : ByteOp}

private theorem echo {w u : Words} {rs : List (Nat × Response)} (win : Window w ps rs u)
    (ne : ps ≠ []) (a : Nat) : ∃ e, (ops (traffic a ps rs)).getLast? = some (false,e) := by
  induction win generalizing a with
  | nil => contradiction
  | @cons w p r t qs us v _ _ next ih =>
    rw [traffic]
    cases qs with
    | nil =>
      refine ⟨(a-1).toUInt8,?_⟩
      simp [traffic,ops,bytes,List.getLast?_append]
    | cons q qs =>
      obtain ⟨e,h⟩ := ih (by simp) (a-1)
      refine ⟨e,?_⟩
      simp only [ops,List.flatMap_cons,List.getLast?_append] at h ⊢
      rw [h]; rfl

private theorem pending (p : parsed ps bs d) (eq : plan d = moved ++ bad :: tail) :
    rxBytes (bad :: tail) ≠ [] := by
  obtain ⟨_,ex⟩ := ServicePilotBootWindow.exchange p.1
  obtain ⟨e,h⟩ := echo ex.window (by intro he; have := p.1; simp [he] at this) 6
  have last : (plan d).getLast? = some (false,e) := by
    rw [plan,p.2.2.2]
    change (bytes hello ++ ops _).getLast? = _
    rw [List.getLast?_append,h]; rfl
  rw [eq,List.getLast?_append,List.getLast?_eq_some_getLast (List.cons_ne_nil bad tail)] at last
  have mem : (false,e) ∈ bad :: tail := by
    apply List.mem_of_getLast?
    rw [List.getLast?_eq_some_getLast (List.cons_ne_nil bad tail)]
    exact last
  have keep : e ∈ rxBytes (bad :: tail) := List.mem_filterMap.mpr ⟨_,mem,rfl⟩
  intro empty
  rw [empty] at keep
  contradiction

theorem recover (p : parsed ps bs d) (eq : plan d = moved ++ bad :: tail) :
    Remainder bs d moved bad tail := by
  obtain ⟨_,ex⟩ := ServicePilotBootWindow.exchange p.1
  have all : rxBytes (plan d) = ServicePilotWireWindow.peer 6 ps := by
    rw [plan,p.2.2.2,rx_ops]
    exact (ServicePilotWireCut.released ex.window 6 []).1
  rw [eq] at all
  have src := p.2.2.1
  rw [← all,rxBytes,List.filterMap_append,List.append_assoc] at src
  have drop : bs.drop (rxBytes moved).length = rxBytes (bad :: tail) ++ d.unread := by
    rw [src]; exact List.drop_left
  refine ⟨⟨_,src.symm⟩,drop,?_,?_,?_⟩
  · cases h : rxBytes (bad :: tail) with
    | nil => exact (pending p eq h).elim
    | cons b rest =>
      refine ⟨b,rest,rfl,by rw [drop,h]; rfl,?_⟩
      intro read
      simp [rxBytes,read] at h
      exact h.1.symm
  · intro write; rw [drop]; simp [rxBytes,write]
  · intro read; rw [drop]; simp [rxBytes,read]

end FormLang.Architecture.ServicePilotCutInput
