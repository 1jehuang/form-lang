import FormLang.Architecture.ServicePilotWirePoll

namespace FormLang.Architecture.ServicePilotCutFrame
open Sys.KService (Response)
open Sys.KServiceABI (Words)
open Sys.KServiceWindow (Packet Window reply)
open ServicePilotWireWindow (framed traffic)
open ServicePilotWirePoll (ByteOp bytes ops)

/-- A cut inside the input, or after the input and up to the echo read.
The singleton window describes the intended exchange, not its completion. -/
def Here (p : Packet) (r : Response) (v : Words) (here : List ByteOp) (bad : ByteOp) : Prop :=
  (∃ i, i < (framed p).length ∧ here = (bytes (.rx (framed p))).take i ∧ bad.1 = false) ∨
  (∃ i, i ≤ 3 ∧ here = bytes (.rx (framed p)) ++
    (bytes (.tx (reply r v.aSlots.toUInt8))).take i ∧ bad.1 = decide (i < 3))

variable {moved tail : List ByteOp} {bad : ByteOp}

private theorem block (tx : Bool) (xs : List UInt8) (rest : List ByteOp)
    (eq : xs.map (tx,·) ++ rest = moved ++ bad :: tail) :
    (∃ i, i < xs.length ∧ moved = (xs.map (tx,·)).take i ∧ bad.1 = tx) ∨
    ∃ ys, moved = xs.map (tx,·) ++ ys ∧ rest = ys ++ bad :: tail := by
  induction xs generalizing moved with
  | nil => exact .inr ⟨moved,rfl,eq⟩
  | cons x xs ih =>
    cases moved with
    | nil =>
      have h := (List.cons.inj eq).1
      exact .inl ⟨0,Nat.zero_lt_succ _,rfl,congrArg Prod.fst h.symm⟩
    | cons y ys =>
      obtain ⟨rfl,e⟩ := List.cons.inj eq
      rcases ih e with ⟨i,h,rfl,d⟩ | ⟨zs,rfl,f⟩
      · exact .inl ⟨i+1,Nat.succ_lt_succ h,rfl,d⟩
      · exact .inr ⟨zs,rfl,f⟩

private theorem exchange (p : Packet) (r : Response) (v : Words) (rest : List ByteOp)
    (eq : bytes (.rx (framed p)) ++ (bytes (.tx (reply r v.aSlots.toUInt8)) ++
      (false,v.aSlots.toUInt8) :: rest) = moved ++ bad :: tail) :
    Here p r v moved bad ∨ ∃ ys, moved = bytes (.rx (framed p)) ++
      (bytes (.tx (reply r v.aSlots.toUInt8)) ++ (false,v.aSlots.toUInt8) :: ys) ∧
      rest = ys ++ bad :: tail := by
  rcases block false (framed p) _ eq with h | ⟨xs,rfl,e⟩
  · exact .inl (.inl h)
  rcases block true (reply r v.aSlots.toUInt8) _ e with ⟨i,h,rfl,d⟩ | ⟨ys,rfl,f⟩
  · change i < 3 at h
    exact .inl (.inr ⟨i,Nat.le_of_lt h,rfl,by simp [d,h]⟩)
  cases ys with
  | nil =>
    have h := (List.cons.inj f).1
    exact .inl (.inr ⟨3,by decide,rfl,congrArg Prod.fst h.symm⟩)
  | cons y ys =>
    obtain ⟨rfl,g⟩ := List.cons.inj f
    exact .inr ⟨ys,rfl,g⟩

variable {w u : Words} {ps : List Packet} {rs : List (Nat × Response)}

/-- Locate the next operation after any strict prefix of post-greeting traffic. -/
theorem split (win : Window w ps rs u) (room : ps.length ≤ w.slots.toNat)
    (credit : ps.length ≤ w.aSlots.toNat) (small : w.aSlots.toNat ≤ 256)
    (eq : ops (traffic w.aSlots.toNat ps rs) = moved ++ bad :: tail) :
    ∃ as' p bs us t r v vs here, ps = as' ++ p :: bs ∧ rs = us ++ (0,r) :: vs ∧
      Window w as' us t ∧ Window t [p] [(0,r)] v ∧
      moved = ops (traffic w.aSlots.toNat as' us) ++ here ∧ Here p r v here bad := by
  induction win generalizing moved with
  | nil => simp [traffic,ops] at eq
  | @cons w p r t ps rs u out ack _ ih =>
    simp only [List.length_cons] at room credit
    have one : Window w [p] [(0,r)] t := .cons out ack (.nil _)
    obtain ⟨_,_,other,_,g,a,_⟩ := Sys.KServiceWindow.complete w [p]
      (by simp; omega) (by simp; omega) small
    obtain ⟨_,rfl⟩ := one.unique other
    simp only [List.length_cons,List.length_nil] at g a
    have debit : w.aSlots.toNat - 1 = t.aSlots.toNat := by omega
    rw [traffic,debit] at eq
    rcases exchange p r t (ops (traffic t.aSlots.toNat ps rs)) eq with h | ⟨ys,join,e⟩
    · exact ⟨[],p,ps,[],w,r,t,rs,moved,rfl,rfl,.nil _,one,rfl,h⟩
    obtain ⟨as',q,bs,us,s,z,v,vs,here,rfl,rfl,pre,next,part,h⟩ :=
      ih (by omega) (by omega) (by omega) e
    refine ⟨p :: as',q,bs,(0,r) :: us,s,z,v,vs,here,rfl,rfl,.cons out ack pre,next,?_,h⟩
    rw [join,part,traffic,debit]
    simp only [ops,List.flatMap_cons,List.append_assoc]
    rfl

end FormLang.Architecture.ServicePilotCutFrame
