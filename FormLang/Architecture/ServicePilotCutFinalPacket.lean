import FormLang.Architecture.ServicePilotCutRx

namespace FormLang.Architecture.ServicePilotCutFinalPacket
open Sys.KService (Response)
open Sys.KServiceABI (Words)
open Sys.KServiceWindow (Window Packet reply ready complete)
open ServicePilotWireWindow (traffic framed)
open ServicePilotWirePoll (ops bytes hello ByteOp)
open ServicePilotWireStop (Refused Cut Reason)
open ServicePilotCutBytes (rxBytes)

private theorem intended {n : Nat} {w t : Words} {qs : List Packet} {rs : List (Nat × Response)}
    {p : Packet} {r : Response} {ticket : UInt8}
    (win : Window w qs rs t) (bound : qs.length < n) (room : n ≤ w.slots.toNat)
    (credit : n ≤ w.aSlots.toNat) (small : w.aSlots.toNat ≤ 256)
    (out : Sys.KServiceAckWire.serial (ready t p) false = some (reply r ticket)) :
    ∃ v, Window t [p] [(0,r)] v ∧ ticket = v.aSlots.toUInt8 := by
  obtain ⟨_,_,other,_,g,a,_⟩ := complete w qs (by omega) (by omega) small
  obtain ⟨_,rfl⟩ := win.unique other
  obtain ⟨_,_,one,_⟩ := complete t [p] (by simp; omega) (by simp; omega) (by omega)
  cases one with
  | cons actual ack _ =>
    have eq := Option.some.inj (out.symm.trans actual)
    simp only [reply,List.cons.injEq] at eq
    rw [eq.2.2.1] at out
    exact ⟨_,.cons out ack (.nil _),eq.2.2.1⟩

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

private theorem locate (p : Packet) (r : Response) (v : Words) (e : UInt8)
    (eq : bytes (.rx (framed p)) ++ (bytes (.tx (reply r v.aSlots.toUInt8)) ++ [(false,e)]) =
      moved ++ bad :: tail) : ServicePilotCutFrame.Here p r v moved bad := by
  rcases block false (framed p) _ eq with h | ⟨xs,rfl,a⟩
  · exact .inl h
  rcases block true (reply r v.aSlots.toUInt8) _ a with ⟨i,h,rfl,d⟩ | ⟨ys,rfl,b⟩
  · change i < 3 at h
    exact .inr ⟨i,Nat.le_of_lt h,rfl,by simp [d,h]⟩
  cases ys with
  | nil => exact .inr ⟨3,by decide,rfl,congrArg Prod.fst (List.cons.inj b).1.symm⟩
  | cons => simp at b

/-- An untransferred echo contributes no received byte, regardless of its value. -/
theorem recover {n : Nat} {w t : Words} {qs : List Packet} {rs : List (Nat × Response)}
    {p : Packet} {r : Response} {ticket : UInt8} {here tail : List ByteOp} {bad : ByteOp}
    (win : Window w qs rs t) (bound : qs.length < n) (room : n ≤ w.slots.toNat)
    (credit : n ≤ w.aSlots.toNat) (small : w.aSlots.toNat ≤ 256)
    (out : Sys.KServiceAckWire.serial (ready t p) false = some (reply r ticket))
    (cut : (bytes (.rx (framed p)) ++ bytes (.tx (reply r ticket)) = here ++ bad :: tail) ∨
      (∃ e : UInt8, bytes (.rx (framed p)) ++ (bytes (.tx (reply r ticket)) ++ [(false,e)]) =
        here ++ bad :: tail)) :
    let moved := bytes hello ++ (ops (traffic w.aSlots.toNat qs rs) ++ here)
    ∃ c, Refused n w (rxBytes moved) c ∧ c.paid <+: (qs ++ [p]) ∧
      ServicePilotCutRx.Location w (qs ++ [p]) moved bad c := by
  obtain ⟨v,one,rfl⟩ := intended win bound room credit small out
  have pos : ServicePilotCutFrame.Here p r v here bad := by
    rcases cut with h | ⟨e,h⟩
    · apply locate (tail := tail ++ [(false,0)]) p r v 0
      rw [← List.append_assoc,h,List.append_assoc,List.cons_append]
    · exact locate p r v e h
  dsimp only
  rw [ServicePilotCutRx.skip]
  rcases pos with ⟨i,lt,rfl,d⟩ | ⟨i,le,rfl,d⟩
  · exact ⟨_,ServicePilotCutRx.short win bound lt,⟨[p],by simp [Cut.paid,Reason.extra]⟩,
      .inr ⟨qs,p,[],rs,t,r,v,_,rfl,win,one,rfl,.inl ⟨i,lt,rfl,d,rfl⟩⟩⟩
  · exact ⟨_,ServicePilotCutRx.missing win bound p _ i,⟨[],List.append_nil _⟩,
      .inr ⟨qs,p,[],rs,t,r,v,_,rfl,win,one,rfl,.inr ⟨i,le,rfl,d,rfl⟩⟩⟩

end FormLang.Architecture.ServicePilotCutFinalPacket
