import FormLang.Architecture.ServicePilotCutFrame
import FormLang.Architecture.ServicePilotCutBytes

namespace FormLang.Architecture.ServicePilotCutRx
open Sys.KService (Response)
open Sys.KServiceABI (Words)
open Sys.KServiceWindow (Window Packet reply)
open Sys.KServiceFraming (frame receive incomplete size roundtrip)
open ServicePilotWireWindow (traffic framed peer)
open ServicePilotWirePoll (ops bytes hello ByteOp)
open ServicePilotWireStop (Refused Cut Reason)
open ServicePilotCutBytes (rxBytes rx_ops)

variable {w t u : Words} {qs ps : List Packet} {rs : List (Nat × Response)}
  {n i : Nat} {p : Packet}

private theorem append (xs ys : List ByteOp) :
    rxBytes (xs ++ ys) = rxBytes xs ++ rxBytes ys := List.filterMap_append

private theorem discard (msg : List UInt8) (i : Nat) :
    rxBytes ((bytes (.tx msg)).take i) = [] := by
  simp [rxBytes,bytes,← List.map_take,Function.comp_def]

theorem skip (xs : List ByteOp) : rxBytes (bytes hello ++ xs) = rxBytes xs := by
  rw [append]; rfl

theorem greeting (w : Words) (pos : 0 < n) (i : Nat) :
    Refused n w (rxBytes ((bytes hello).take i)) ⟨[],.short⟩ := by
  rw [hello,discard]
  exact ⟨pos,[],w,[],.nil _,rfl,rfl⟩

private theorem truncated (lt : i < (framed p).length) :
    receive ((framed p).take i) = none := by
  match i with
  | 0 | 1 => rfl
  | j+2 =>
    have h := p.property
    have len : size (UInt8.ofNat p.val.length) (UInt8.ofNat (p.val.length / 256)) =
        p.val.length := by
      simp only [size,UInt8.toNat_ofNat']
      omega
    simp only [framed,frame,List.length_cons] at lt
    simp only [framed,frame,List.take_succ_cons]
    apply incomplete
    · rw [len]; exact h
    · rw [len,List.length_take]; omega

private theorem front (win : Window w qs rs t) (xs : List ByteOp) :
    rxBytes (ops (traffic w.aSlots.toNat qs rs) ++ xs) = peer w.aSlots.toNat qs ++ rxBytes xs := by
  rw [append,rx_ops,(ServicePilotWireCut.released win _ []).1]

theorem short (win : Window w qs rs t) (bound : qs.length < n) (lt : i < (framed p).length) :
    Refused n w (rxBytes (ops (traffic w.aSlots.toNat qs rs) ++
      (bytes (.rx (framed p))).take i)) ⟨qs,.short⟩ := by
  rw [front win]
  refine ⟨bound,rs,t,(framed p).take i,win,?_,truncated lt⟩
  simp [rxBytes,bytes,← List.map_take,Function.comp_def]

theorem missing (win : Window w qs rs t) (bound : qs.length < n) (p : Packet)
    (msg : List UInt8) (i : Nat) :
    Refused n w (rxBytes (ops (traffic w.aSlots.toNat qs rs) ++
      (bytes (.rx (framed p)) ++ (bytes (.tx msg)).take i))) ⟨qs,.missing p⟩ := by
  rw [front win,append,discard]
  refine ⟨bound,rs,t,framed p,win,?_,?_⟩
  · simp [rxBytes,bytes,Function.comp_def]
  · simpa [Reason.atEnd,framed] using roundtrip p.val [] p.property

/-- Exact position of the first untransferred byte: greeting, frame, or reply/echo. -/
def Location (w : Words) (ps : List Packet) (moved : List ByteOp) (bad : ByteOp) (c : Cut) : Prop :=
  (∃ i, moved = (bytes hello).take i ∧ i < 5 ∧ bad.1 = true ∧ c = ⟨[],.short⟩) ∨
  ∃ qs p bs us t r v here, ps = qs ++ p :: bs ∧ Window w qs us t ∧ Window t [p] [(0,r)] v ∧
    moved = bytes hello ++ (ops (traffic w.aSlots.toNat qs us) ++ here) ∧
    ((∃ i, i < (framed p).length ∧ here = (bytes (.rx (framed p))).take i ∧
        bad.1 = false ∧ c = ⟨qs,.short⟩) ∨
     (∃ i, i ≤ 3 ∧ here = bytes (.rx (framed p)) ++
        (bytes (.tx (reply r v.aSlots.toUInt8))).take i ∧ bad.1 = decide (i < 3) ∧
        c = ⟨qs,.missing p⟩))

private theorem greetOrLog {moved tail log : List ByteOp} {bad : ByteOp}
    (eq : bytes hello ++ log = moved ++ bad :: tail) :
    (∃ xs, moved = bytes hello ++ xs ∧ log = xs ++ bad :: tail) ∨
    (moved = (bytes hello).take moved.length ∧ moved.length < 5 ∧ bad.1 = true) := by
  rcases List.append_eq_append_iff.mp eq with h | ⟨ys,h,e⟩
  · exact .inl h
  cases ys with
  | nil => exact .inl ⟨[],by simp [h],e.symm⟩
  | cons y ys =>
    obtain ⟨rfl,_⟩ := List.cons.inj e
    have mem : bad ∈ bytes hello := by rw [h]; simp
    rw [hello,bytes,List.mem_map] at mem
    obtain ⟨b,_,rfl⟩ := mem
    have len : (bytes hello).length = 5 := rfl
    rw [h,List.length_append,List.length_cons] at len
    exact .inr ⟨by rw [h,List.take_left],by omega,rfl⟩

/-- A greeting can be interrupted even for an empty window. A refusal,
by contrast, needs at least one requested exchange. -/
theorem recover {moved tail : List ByteOp} {bad : ByteOp} (win : Window w ps rs u)
    (room : ps.length ≤ w.slots.toNat) (credit : ps.length ≤ w.aSlots.toNat)
    (small : w.aSlots.toNat ≤ 256) (pos : 0 < ps.length)
    (eq : ops (hello :: traffic w.aSlots.toNat ps rs) = moved ++ bad :: tail) :
    ∃ c, Refused ps.length w (rxBytes moved) c ∧ c.paid <+: ps ∧
      (c.reason = .short ∨ ∃ p, c.reason = .missing p) ∧ Location w ps moved bad c := by
  change bytes hello ++ ops (traffic w.aSlots.toNat ps rs) = _ at eq
  rcases greetOrLog eq with ⟨xs,rfl,e⟩ | ⟨h,lt,d⟩
  · rw [skip]
    obtain ⟨qs,p,bs,us,t,r,v,vs,here,rfl,_,pre,one,rfl,cut⟩ :=
      ServicePilotCutFrame.split win room credit small e
    have bound : qs.length < (qs ++ p :: bs).length := by simp
    rcases cut with ⟨i,lt,rfl,d⟩ | ⟨i,le,rfl,d⟩
    · exact ⟨_,short pre bound lt,⟨p :: bs,by simp [Cut.paid,Reason.extra]⟩,.inl rfl,
        .inr ⟨qs,p,bs,us,t,r,v,_,rfl,pre,one,rfl,.inl ⟨i,lt,rfl,d,rfl⟩⟩⟩
    · exact ⟨_,missing pre bound p _ i,⟨bs,by simp [Cut.paid,Reason.extra]⟩,.inr ⟨p,rfl⟩,
        .inr ⟨qs,p,bs,us,t,r,v,_,rfl,pre,one,rfl,.inr ⟨i,le,rfl,d,rfl⟩⟩⟩
  · have g := greeting w pos moved.length
    rw [← h] at g
    exact ⟨_,g,⟨ps,rfl⟩,.inl rfl,.inl ⟨_,h,lt,d,rfl⟩⟩

end FormLang.Architecture.ServicePilotCutRx
