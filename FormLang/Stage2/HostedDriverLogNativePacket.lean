import FormLang.Stage2.HostedDriverLogCore
import FormLang.Stage2.HostPortLog

/-! Interpret a driver log descriptor in its actual command snapshot. Both
stdout and stderr take the print handler's copy path for a nonempty buffer.
This module does not assume a syscall, or identify the two descriptors. -/
namespace FormLang.Stage2.HostedDriver
open ProofDriver (read read_at read_length)

/-- Bounds on the stored words, not on a truncating byte conversion. -/
structure Reporting.Buffer (m : Mem) (a n : Nat) : Prop where
  positive : 0 < n
  cap : n ≤ 131072
  limit : a + n ≤ LinuxSeed.hostWords
  bytes : ∀ i, i < n → m (a+i) < 256

variable {m : Mem} {a n cmd id : Nat} {e : Event}

theorem LogLiteral.size (h : LogLiteral m id) : m (2000+id) ≤ 32768 := by
  have lo := h.lo
  have hi := h.hi
  omega

theorem LogLiteral.buffer (h : LogLiteral m id) : Reporting.Buffer m (m (1000+id)) (m (2000+id)) :=
  ⟨h.positive, Nat.le_trans h.size (by decide), Nat.le_trans h.hi (by decide), h.bytes⟩

theorem LogLiteral.stable (h : LogLiteral m id) (i : Nat) (_hi : i < m (2000+id)) :
    LogStable (m (1000+id)+i) := by
  have := h.lo
  unfold LogStable
  omega

theorem Reporting.Buffer.bounds (buf : Buffer m a n) : HostPort.Print.Bounds a (read m a n) := by
  have start := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right buf.positive) buf.limit
  refine ⟨⟨by rw [read_length]; exact buf.cap, start, by rw [read_length]; exact buf.limit⟩,
    by rw [read_length]; exact buf.positive, ?_⟩
  intro v hit
  obtain ⟨i, inRange, rfl⟩ := List.mem_map.mp hit
  exact buf.bytes i (List.mem_range.mp inRange)

/-- The payload is the material read from this occurrence, regardless of
whether it came from a stable region or from a temporary buffer. -/
theorem LogEvent.packet (h : LogEvent cmd m e) (hc : cmd = 2 ∨ cmd = 3) :
    HostPort.Print.Packet (e.before 9996) (HostPort.Log.text e) e :=
  ⟨by rw [h.command]; exact hc, rfl, read_length.symm, read_at, h.reply⟩

/-- For a stable descriptor the packet can also be indexed by the original
memory. Its equality to the syscall payload does not use pointer uniqueness. -/
theorem LogEvent.printReady (h : LogEvent cmd m e) (hc : cmd = 2 ∨ cmd = 3)
    (pair : logPair e = (a,n)) (buf : Reporting.Buffer m a n)
    (stable : ∀ i, i < n → LogStable (a+i)) :
    HostPort.Print.Packet a (read m a n) e ∧ HostPort.Print.Bounds a (read m a n) ∧
      HostPort.Log.text e = read m a n := by
  have addr : e.before 9996 = a := congrArg Prod.fst pair
  have len : e.before 9997 = n := congrArg Prod.snd pair
  have same : HostPort.Log.text e = read m a n := by
    rw [HostPort.Log.text, addr, len]
    apply List.map_congr_left
    intro i hi
    exact h.frame _ (stable i (List.mem_range.mp hi))
  have packet := h.packet hc
  rw [addr, same] at packet
  exact ⟨packet, buf.bounds, same⟩

end FormLang.Stage2.HostedDriver
