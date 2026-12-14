import FormLang.Sys.KServiceMailbox

/-!
Serial replies within one non-replenishing mailbox uptime. The transport must
route the echo back to the original trusted channel. The credit byte neither
identifies nor authenticates that channel: peers can have equal credits.
-/
namespace FormLang.Sys.KServiceAckWire
open KServiceMailbox KServiceABI

/-- Status, value, remaining credit. Refuse an unrepresentable ticket rather
than emitting a truncated echo target. -/
def serial (d : Device) (i : Bool) : Option (List UInt8) := do
  let (n, status, value) ← read d i
  if n.toNat ≤ 255 then some [status, value, n.toUInt8] else none

/-- The channel comes from the transport, not the packet. -/
def echo (d : Device) (i : Bool) (b : UInt8) := ack d i b.toUInt64

theorem credit_invariant {d i} (bound : (ticket d i).toNat ≤ 255) (es : List Event) :
    (ticket (es.foldl act d) i).toNat ≤ 255 :=
  Nat.le_trans (monotone d es i) bound

private theorem read_ticket {d i n p} (h : read d i = some (n,p)) : ticket d i = n := by
  cases e : slot d i <;> simp [KServiceMailbox.read,e] at h
  exact h.1

theorem exact_reply {d i n p} (bound : (ticket d i).toNat ≤ 255)
    (h : read d i = some (n,p)) :
    serial d i = some [p.1, p.2, n.toUInt8] ∧ n.toUInt8.toUInt64 = n := by
  rw [read_ticket h] at bound
  refine ⟨by simp [serial,h,bound], UInt64.toNat_inj.mp ?_⟩
  rw [UInt8.toNat_toUInt64, UInt64.toNat_toUInt8, Nat.mod_eq_of_lt (by omega)]

theorem reject_overflow {d i n p} (h : read d i = some (n,p)) (big : 255 < n.toNat) :
    serial d i = none := by simp [serial,h,Nat.not_le.mpr big]

/-- Every emitted frame is exactly three bytes and widens to the full read,
even without assuming an initial bound. Conversely every such read emits it. -/
theorem serial_iff {d i bytes} : serial d i = some bytes ↔
    ∃ s v b : UInt8, bytes = [s,v,b] ∧ read d i = some (b.toUInt64,s,v) := by
  constructor
  · intro out
    cases h : read d i with
    | none => simp [serial,h] at out
    | some r =>
      obtain ⟨n,p⟩ := r
      by_cases bound : (ticket d i).toNat ≤ 255
      · obtain ⟨frame,wide⟩ := exact_reply bound h
        exact ⟨p.1,p.2,n.toUInt8,Option.some.inj (out.symm.trans frame),by rw [wide]⟩
      · rw [read_ticket h] at bound
        rw [reject_overflow h (Nat.lt_of_not_ge bound)] at out
        contradiction
  · rintro ⟨s,v,b,rfl,h⟩
    have bound : (ticket d i).toNat ≤ 255 := by
      rw [read_ticket h,UInt8.toNat_toUInt64]
      have hb : b.toNat < 256 := b.toNat_lt_size
      omega
    obtain ⟨frame,wide⟩ := exact_reply bound h
    rw [UInt8.toUInt64_inj.mp wide] at frame
    exact frame

theorem read_frame {d i s v b} (out : serial d i = some [s,v,b]) :
    read d i = some (b.toUInt64,s,v) := by
  obtain ⟨_,_,_,eq,h⟩ := serial_iff.mp out
  simp only [List.cons.injEq] at eq
  obtain ⟨rfl,rfl,rfl,_⟩ := eq
  exact h

theorem echo_exact {d i s v b} (out : serial d i = some [s,v,b]) (m : UInt8) :
    echo d i m = if m = b then some (put d i .empty) else none := by
  simp [echo,ack,read_frame out,UInt8.toUInt64_inj]

/-- A later commit on the original channel invalidates the old echo, with
arbitrary events both before that commit and after it. -/
theorem stale_echo {d i s v b} (out : serial d i = some [s,v,b])
    (before after : List Event) {p t}
    (ok : advance (before.foldl act d).words (inbox (before.foldl act d)) = some (i,p,t)) :
    echo (after.foldl act (service (before.foldl act d))) i b = none := by
  have prior := monotone d before i
  rw [read_ticket (read_frame out)] at prior
  have dec := debit ok i
  simp only [↓reduceIte] at dec
  have later := monotone (service (before.foldl act d)) after i
  have ne : b.toUInt64 ≠ ticket (after.foldl act (service (before.foldl act d))) i := by
    intro eq
    rw [eq] at prior
    omega
  cases h : slot (after.foldl act (service (before.foldl act d))) i <;>
    simp [echo,ack,KServiceMailbox.read,h,ne]

end FormLang.Sys.KServiceAckWire
