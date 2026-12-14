import FormLang.Sys.KServiceFraming
import FormLang.Sys.KServiceMailbox

/-!
One post-boot stop-and-wait exchange. A trusted peer owns channel false.
Both slots start empty and there are no competing transitions between submit,
the one service poll, read and acknowledgement. The stream is already buffered.
This does not establish UART delivery, physical publication ordering or timing.
-/
namespace FormLang.Sys.KServiceStream
open KServiceABI KServiceArbiter KServiceFraming KServiceMailbox KServiceSession

/-- The last available global or local credit is enough, even on the peer's turn. -/
private theorem single (w : Words) (x : Input) (room : 0 < w.slots.toNat)
    (credit : 0 < w.aSlots.toNat) :
    ∃ p t, advance w (inbox ⟨w, .pending x, .empty⟩) = some (false,p,t) := by
  let d : Device := ⟨w, .pending x, .empty⟩
  have ok : Eligible (unpack w).state (mail (inbox d)) false :=
    ⟨by simp [mail,inbox,slot,d], Nat.ne_of_gt room, Nat.ne_of_gt credit⟩
  cases a : advance w (inbox d) with
  | none =>
    have idleTick := (KServiceABI.idle _ _).mp a
    cases e : select (unpack w).state (mail (inbox d)) (unpack w).turn with
    | some v => simp [tick,e] at idleTick
    | none =>
      obtain ⟨l,r⟩ := (KServiceArbiter.idle _ _ _).mp e
      cases h : (unpack w).turn
      · rw [h] at l; exact (l ok).elim
      · rw [h] at r; exact (r ok).elim
  | some v =>
    obtain ⟨i,p,t⟩ := v
    cases i
    · exact ⟨p,t,rfl⟩
    · obtain ⟨_,src,_⟩ := source (d := d) a
      contradiction

/-- The exact submitted bytes determine the owner-zero session step. The read
returns its canonical reply and post-debit ticket. Echoing it restores two
empty slots with the committed words, ready to continue on precisely `suffix`.
No inner decoding assumption is needed. -/
theorem delivery (w : Words) (bytes suffix : List UInt8) (bounded : bytes.length ≤ 268)
    (room : 0 < w.slots.toNat) (credit : 0 < w.aSlots.toNat) :
    let stream := frame bytes bounded ++ suffix
    let pending : Device := ⟨w, .pending (.packet bytes bounded), .empty⟩
    receive stream = some (.packet bytes bounded, suffix) ∧
    submit ⟨w,.empty,.empty⟩ false (.packet bytes bounded) = some pending ∧
    ∃ r t, service pending = ⟨t,.ready (encode r),.empty⟩ ∧
      read (service pending) false = some (t.aSlots,encode r) ∧
      Step (unpack w).state.bank ⟨0,bytes⟩ r (unpack t).state.bank ∧
      ((Frame.mk 0 bytes).decode = none → encode r = (0,0) ∧
        (unpack t).state.bank = (unpack w).state.bank) ∧
      t.slots.toNat + 1 = w.slots.toNat ∧ t.aSlots.toNat + 1 = w.aSlots.toNat ∧
      t.bSlots = w.bSlots ∧
      ack (service pending) false t.aSlots = some ⟨t,.empty,.empty⟩ ∧
      (w.aSlots.toNat ≤ 256 → ∀ echo : UInt8,
        ack (service pending) false echo.toUInt64 = some ⟨t,.empty,.empty⟩ ↔
          echo = t.aSlots.toUInt8) ∧
      (receive stream).bind resume = some suffix := by
  intro stream pending
  have recv := KServiceFraming.roundtrip bytes suffix bounded
  refine ⟨recv,rfl,?_⟩
  obtain ⟨p,t,a⟩ := single w (.packet bytes bounded) room credit
  change advance pending.words (inbox pending) = some (false,p,t) at a
  obtain ⟨r,receipt,step⟩ := exact_step a
  obtain ⟨_,bs,src,poll⟩ := delivers step
  change some bytes = some bs at src
  cases Option.some.inj src
  have hist := History.cons a (f := bytes) rfl receipt (.nil t)
  have commit : service pending = ⟨t,.ready (encode r),.empty⟩ := by
    rw [service,a,canonical.mp receipt]; rfl
  have localCost := debit a false
  have peerCost := debit a true
  rw [commit] at localCost peerCost
  have one := (KServicePump.correct poll).2
  refine ⟨r,t,commit,?_,one,?_,hist.refines.2,localCost,
    UInt64.toNat_inj.mp ?_,?_,?_,?_⟩
  · rw [commit]; rfl
  · intro bad
    obtain ⟨rejected,same⟩ := one.malformed_unchanged bad
    exact ⟨by rw [rejected]; rfl,same⟩
  · exact peerCost
  · rw [commit]; simp [ack,KServiceMailbox.read,slot,ticket,put]
  · intro small echo
    change t.aSlots.toNat + 1 = w.aSlots.toNat at localCost
    have fitsByte : t.aSlots.toNat < 256 := by omega
    rw [commit]
    simp [ack,KServiceMailbox.read,slot,ticket,put,← UInt64.toNat_inj,
      ← UInt8.toNat_inj,Nat.mod_eq_of_lt fitsByte]
  · unfold stream; rw [recv]; rfl

end FormLang.Sys.KServiceStream
