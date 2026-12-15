import FormLang.Architecture.ServicePilotCutBytes

/-! RX supply only. TX greeting and replies count towards polling, not input. -/
namespace FormLang.Architecture.ServicePilotSerialSupply
open Sys.KServiceWindow (Packet)
open Sys.KServiceFraming (frame receive roundtrip)
open ServicePilotMailExamples (serial)
open ServicePilotWireWindow (Block Bytes peer framed)
open ServicePilotWireStop (Cut Reason Refused)
open ServicePilotWireCut (Stopped received Last partialRx released exists_stopped)
open ServicePilotPollStop (waits)

private theorem frame_bound (p : Packet) : (framed p).length ≤ 270 := by
  simp only [framed, frame, List.length_cons]
  have := p.property
  omega

private theorem peer_aux (a : Nat) (ps : List Packet) : (peer a ps).length ≤ 271 * ps.length := by
  induction ps generalizing a with
  | nil => simp [peer]
  | cons p ps ih =>
    rw [peer, List.length_append, List.length_cons, List.length_cons]
    have := ih (a-1)
    have := frame_bound p
    omega

theorem peer_bound (ps : List Packet) : (peer 6 ps).length ≤ 271 * ps.length := peer_aux 6 ps

private theorem short {bs : Bytes} (cut : receive bs = none) : bs.length < 270 := by
  match bs with
  | [] | [_] => simp
  | lo :: hi :: rest =>
    simp only [receive] at cut
    split at cut
    · split at cut
      · contradiction
      · rename_i incomplete
        rw [List.length_take] at incomplete
        simp only [List.length_cons]
        omega
    · contradiction

private theorem terminal {t why last unread} (h : Last t why last unread) :
    (received last).length + (waits why).toNat ≤ 271 := by
  cases h with
  | @short bs cut =>
    have len := short cut
    cases bs <;> simp [partialRx, received, waits] at len ⊢ <;> omega
  | oversized => simp [received, waits]
  | @missing p _ _ _ => simpa [received, waits] using frame_bound p
  | @wrong p _ _ _ _ _ _ => simpa [received, waits] using frame_bound p

variable {bs unread : Bytes} {c : Cut} {log : List Block}

theorem bound (wire : Stopped 6 serial bs c log unread) :
    (received log).length + (waits c.reason).toNat ≤ 1626 := by
  obtain ⟨rs,t,last,win,rfl,h⟩ := wire.shape
  have eq := (released win serial.aSlots.toNat []).1
  have pre := peer_aux serial.aSlots.toNat c.released
  have tail := terminal h
  have := wire.before
  simp only [received, List.flatMap_append, List.length_append] at eq tail ⊢
  rw [eq]
  omega

private theorem exhausted {t why last unread} (h : Last t why last unread)
    (w : waits why = true) : unread = [] := by
  cases h <;> first | rfl | contradiction

theorem no_wait (wire : Stopped 6 serial bs c log unread) (enough : 1626 ≤ bs.length) :
    waits c.reason = false := by
  cases w : waits c.reason with
  | false => rfl
  | true =>
    obtain ⟨_,_,_,_,_,h⟩ := wire.shape
    rw [wire.input, exhausted h w, List.append_nil] at enough
    have cap := bound wire
    rw [w, Bool.toNat_true] at cap
    omega

private theorem strides (p : Packet) (full : (framed p).length = 270) (a n : Nat) :
    (peer a (List.replicate n p)).length = 271 * n := by
  induction n generalizing a with
  | zero => simp [peer]
  | succ n ih =>
    rw [List.replicate_succ, peer, List.length_append, List.length_cons, full, ih]
    omega

/-- Five acknowledged maximum packets and a sixth with no echo. -/
theorem sharp : ∃ bs ps p log, Stopped 6 serial bs ⟨ps, .missing p⟩ log [] ∧
    ps.length = 5 ∧ bs.length = 1625 := by
  let p : Packet := ⟨List.replicate 268 0, by rw [List.length_replicate]; exact Nat.le_refl _⟩
  have full : (framed p).length = 270 := by
    simp only [framed, frame, p, List.length_cons, List.length_replicate]
  let ps := List.replicate 5 p
  have five : ps.length = 5 := List.length_replicate
  have room : ps.length ≤ serial.slots.toNat := by rw [five]; decide
  have credit : ps.length ≤ serial.aSlots.toNat := by rw [five]; decide
  obtain ⟨rs,t,win,_⟩ := Sys.KServiceWindow.complete serial ps room credit (by decide)
  let src := peer serial.aSlots.toNat ps ++ framed p
  have fail : Refused 6 serial src ⟨ps, .missing p⟩ := by
    refine ⟨show ps.length < 6 by omega, rs,t,framed p,win,rfl,?_⟩
    simpa only [Reason.atEnd, framed, List.append_nil] using roundtrip p.val [] p.property
  obtain ⟨blocks,rest,wire⟩ := exists_stopped fail (by decide) (by decide) (by decide)
  obtain ⟨_,_,_,_,_,last⟩ := wire.shape
  have empty := exhausted last rfl
  subst rest
  refine ⟨src,ps,p,blocks,wire,five,?_⟩
  unfold src ps
  rw [List.length_append, strides p full, full]

#print axioms sharp
#print axioms peer_bound
#print axioms bound
#print axioms no_wait
end FormLang.Architecture.ServicePilotSerialSupply
