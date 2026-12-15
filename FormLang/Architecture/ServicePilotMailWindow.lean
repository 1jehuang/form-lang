import FormLang.Sys.KServiceWindow

/-!
# A stop-and-wait window as a concrete mailbox trace

The schedule needs only the initial channel credit and the buffered packets.
Each poll is bracketed by the offer and the successful echo on channel zero.
This models atomic events without intervening writers or resets, not wire I/O.
-/
namespace FormLang.Architecture.ServicePilotMailWindow
open Sys Sys.KService Sys.KServiceABI Sys.KServiceSession Sys.KServiceMailbox
  Sys.KServiceWindow Sys.KServiceAckWire

/-- Predict the echo from the post-debit credit, not from the response list. -/
def events (w : Words) (ps : List Packet) : List Event :=
  go w.aSlots.toNat ps
where
  go (credit : Nat) : List Packet → List Event
    | [] => []
    | p :: ps =>
      let next := credit - 1
      .offer false (.packet p.val p.property) :: .poll ::
        .release false next.toUInt8.toUInt64 :: go next ps

private def pending (w : Words) (p : Packet) : Device :=
  ⟨w,.pending (.packet p.val p.property),.empty⟩

private theorem polled {w p r t}
    (out : serial (ready w p) false = some (reply r t.aSlots.toUInt8))
    (released : echo (ready w p) false t.aSlots.toUInt8 = some ⟨t,.empty,.empty⟩) :
    advance (pending w p).words (inbox (pending w p)) = some (false,encode r,t) := by
  have seen : KServiceMailbox.read (service (pending w p)) false =
      some (t.aSlots.toUInt8.toUInt64,encode r) := read_frame out
  rw [binding out, ite_eq_left rfl] at released
  change some (put (service (pending w p)) false .empty) = _ at released
  unfold service at seen released
  cases ok : advance (pending w p).words (inbox (pending w p)) with
  | none => rw [ok] at seen; contradiction
  | some v =>
    obtain ⟨i,q,u⟩ := v
    rw [ok] at seen released
    cases i
    · have payload : q = encode r := congrArg Prod.snd (Option.some.inj seen)
      have words : u = t := congrArg Device.words (Option.some.inj released)
      rw [payload, words]
    · contradiction

private theorem logged {d : Device} {i q t bytes r}
    (ok : advance d.words (inbox d) = some (i,q,t))
    (src : mail (inbox d) i = some bytes) (receipt : decode q = some r) (es : List Event) :
    committed d (.poll :: es) = (⟨i.toNat,bytes⟩,r) :: committed (service d) es := by
  rw [committed]
  change (do
    let (j,p,_) ← advance d.words (inbox d)
    let bs ← mail (inbox d) j
    let a ← decode p
    return (Frame.mk j.toNat bs,a) : Option (Frame × Response)).toList ++
      committed (service d) es = _
  simp [ok, src, receipt]

/-- Exactly the window's requests and tagged responses are committed, in
order, and the last echo leaves both slots empty at the retained words. -/
theorem realizes {w ps rs u} (win : Window w ps rs u)
    (room : ps.length ≤ w.slots.toNat) (credit : ps.length ≤ w.aSlots.toNat)
    (small : w.aSlots.toNat ≤ 256) :
    let d : Device := ⟨w,.empty,.empty⟩
    let es := events w ps
    es.foldl act d = ⟨u,.empty,.empty⟩ ∧ committedFrames d es = ps.map request ∧
      committedReceipts d es = rs := by
  induction win with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | @cons w p r t ps rs u out released _ ih =>
    simp only [List.length_cons] at room credit
    have single : Window w [p] [(0,r)] t := .cons out released (.nil _)
    obtain ⟨_,_,one,_,g,a,_⟩ := KServiceWindow.complete w [p]
      (by simp; omega) (by simp; omega) small
    obtain ⟨_,rfl⟩ := single.unique one
    simp only [List.length_cons, List.length_nil] at g a
    obtain ⟨final,frames,receipts⟩ := ih (by omega) (by omega) (by omega)
    have next : w.aSlots.toNat - 1 = t.aSlots.toNat := by omega
    have schedule : events w (p :: ps) = .offer false (.packet p.val p.property) ::
        .poll :: .release false t.aSlots.toUInt8.toUInt64 :: events t ps := by
      unfold events
      rw [events.go, next]
      rfl
    have cleared : act (ready w p) (.release false t.aSlots.toUInt8.toUInt64) =
        ⟨t,.empty,.empty⟩ := by
      unfold echo at released
      rw [act, released, Option.getD_some]
    have log : committed ⟨w,.empty,.empty⟩ (events w (p :: ps)) =
        (request p,r) :: committed ⟨t,.empty,.empty⟩ (events t ps) := by
      rw [schedule]
      change committed (pending w p) (.poll :: .release false t.aSlots.toUInt8.toUInt64 ::
        events t ps) = _
      rw [logged (polled out released) (bytes := p.val) rfl (canonical.mpr rfl)]
      rw [← cleared]
      rfl
    dsimp only
    refine ⟨?_,?_,?_⟩
    · rw [schedule]
      change (events t ps).foldl act (act (ready w p) (.release false t.aSlots.toUInt8.toUInt64)) = _
      rw [cleared]
      exact final
    · rw [committedFrames, log, List.map_cons, List.map_cons]
      exact congrArg (request p :: ·) frames
    · rw [committedReceipts, log, List.map_cons]
      exact congrArg ((0,r) :: ·) receipts

end FormLang.Architecture.ServicePilotMailWindow
