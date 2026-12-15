import FormLang.Architecture.ServicePlatformRun
import FormLang.Sys.X86PortMmio

/-! Relate the terminal monitor to runs allowed by the PC16550D (SNLS378C)
model. Only the DONE suffix is covered. Queueing is not delivery on a wire,
and neither device conformance nor execution of port instructions is proved. -/
namespace FormLang.Architecture.ServicePlatformUart
open Backend.X64 Sys.X86PortMmio ServiceFinish
open BootSerialReturn (thre)

/-- Reads in program order. Every read of putc is an 8-bit COM1 LSR read. -/
def samples (tr : List Event) : List Nat := tr.filterMap fun
  | .rd _ _ _ v => some v
  | .wr .. => none

/-- Match only the consumed low bytes, without constraining future samples. -/
def Matches (lsr : Nat → Nat) : Nat → List Nat → Prop
  | _, [] => True
  | n, v :: vs => v = lsr n % 256 ∧ Matches lsr (n+1) vs

private theorem bit (x : Nat) : (x % 256).testBit 5 = true ↔ thre x := by
  unfold thre
  constructor
  · intro hit eq
    have h := congrArg (fun a : Nat => a.testBit 5) eq
    simp [Nat.testBit_and, hit, show (32 : Nat).testBit 5 = true by decide] at h
  · intro hit
    apply Decidable.byContradiction
    intro miss
    apply hit
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, show (32 : Nat) = 2^5 from rfl, Nat.testBit_two_pow]
    by_cases e : 5 = i
    · subst i; simpa using miss
    · simp [e]

variable {lsr : Nat → Nat} {n B c : Nat} {s t : Uart} {tr : List Event} {ok : Bool}

private theorem cursor (run : Sys.X86PortMmio.Run uart16550 s (putc c B) tr ok t)
    (same : Matches lsr n (samples tr)) :
    poll lsr n B = (if ok then some (n + (samples tr).length) else none) ∧
      (ok = false → (samples tr).length = B) := by
  induction B generalizing n s t tr ok with
  | zero => cases run; exact ⟨rfl, fun _ => rfl⟩
  | succ B ih =>
    cases run with
    | @rd _ _ _ _ _ _ v _ tail _ _ _ rest =>
      change Matches lsr n (v :: samples tail) at same
      obtain ⟨eq, next⟩ := same
      subst v
      by_cases hit : thre (lsr n)
      · simp only [(bit _).mpr hit, ite_true] at rest
        cases rest with
        | wr _ _ _ done =>
          cases done
          exact ⟨poll_some_iff.mpr ⟨0, Nat.zero_lt_succ _, rfl, hit, by simp⟩, by simp⟩
      · simp only [bit, hit, ite_false] at rest
        obtain ⟨p, count⟩ := ih rest next
        have busy : lsr n % 256 &&& 32 = 0 := Decidable.byContradiction hit
        rw [poll, ite_eq_left busy, p]
        change (if ok then some (n+1+(samples tail).length) else none) =
          (if ok then some (n+((samples tail).length+1)) else none) ∧ _
        exact ⟨by rw [Nat.add_right_comm n 1, Nat.add_assoc],
          fun h => congrArg Nat.succ (count h)⟩

/-- The actual read count determines the successful cursor. Timeout consumes
exactly the budget and leaves the queue unchanged, including for B = 0. -/
theorem putc_exact (run : Sys.X86PortMmio.Run uart16550 s (putc c B) tr ok t)
    (same : Matches lsr n (samples tr)) :
    (ok = true ↔ poll lsr n B = some (n + (samples tr).length)) ∧
    (ok = true → t.sent = s.sent ++ [c]) ∧
    (ok = false ↔ poll lsr n B = none) ∧
    (ok = false → (samples tr).length = B ∧ t.sent = s.sent) := by
  obtain ⟨p, count⟩ := cursor run same
  rw [p, putc_spec _ _ run]
  cases ok <;> simp_all

/-- A sequence of putc attempts stopping at the first timeout. The queue is
threaded exactly. Between attempts THRE may remain clear or become set: the
next run chooses a fresh initial readiness bit, not a fresh queue. -/
inductive Attempts (lsr : Nat → Nat) (B : Nat) :
    Nat → List Nat → Receipt.Bytes → Option Nat → List Nat → Prop where
  | done (n q) : Attempts lsr B n q [] (some n) q
  | timeout {n : Nat} {s t : Uart} {tr : List Event} {b : UInt8} {bs : Receipt.Bytes}
      (run : Sys.X86PortMmio.Run uart16550 s (putc b.toNat B) tr false t)
      (same : Matches lsr n (samples tr)) :
      Attempts lsr B n s.sent (b :: bs) none t.sent
  | step {n : Nat} {s t : Uart} {tr : List Event} {b : UInt8} {bs : Receipt.Bytes}
      {last : Option Nat} {q : List Nat}
      (run : Sys.X86PortMmio.Run uart16550 s (putc b.toNat B) tr true t)
      (same : Matches lsr n (samples tr))
      (tail : Attempts lsr B (n + (samples tr).length) t.sent bs last q) :
      Attempts lsr B n s.sent (b :: bs) last q

/-- The matching premise is realizable for any stream if initial THRE is
free. A busy read permits either next readiness bit in the device model. -/
private theorem realizable (lsr : Nat → Nat) (c : UInt8) (B n : Nat) (q : List Nat) :
    ∃ s tr ok t, s.sent = q ∧ Sys.X86PortMmio.Run uart16550 s (putc c.toNat B) tr ok t ∧
      Matches lsr n (samples tr) := by
  induction B generalizing n with
  | zero => exact ⟨⟨false, q⟩, [], false, _, rfl, .ret _ _, trivial⟩
  | succ B ih =>
    let v := lsr n % 256
    have fits : Width.b8.fits v := Nat.mod_lt _ (by decide : 0 < 256)
    by_cases hit : v.testBit 5 = true
    · let s : Uart := ⟨true, q⟩
      refine ⟨s, [.rd .port (base+5) .b8 v, .wr .port base .b8 c.toNat],
        true, ⟨false, q ++ [c.toNat]⟩, rfl,
        .rd (v := v) (s₁ := s) rfl ⟨fits, ?_⟩ ?_, ?_⟩
      · simp [s, hit]
      · simp only [hit, ↓reduceIte]
        exact .wr rfl c.toBitVec.isLt (by simp [uart16550, s]) (.ret _ _)
      · exact ⟨rfl, trivial⟩
    · obtain ⟨s, tr, ok, t, eq, run, same⟩ := ih (n+1)
      refine ⟨⟨false, q⟩, .rd .port (base+5) .b8 v :: tr, ok, t, rfl,
        .rd (s₁ := s) rfl ⟨fits, ?_⟩ ?_, ⟨rfl, same⟩⟩
      · simp [eq, Bool.eq_false_iff.mpr hit]
      · rw [ite_eq_right hit]; exact run

/-- No fairness assumption on the monitor input is needed for existence. -/
theorem attempts_exist (lsr : Nat → Nat) (B n : Nat) (q : List Nat) (bs : Receipt.Bytes) :
    ∃ last out, Attempts lsr B n q bs last out := by
  induction bs generalizing n q with
  | nil => exact ⟨_, _, .done n q⟩
  | cons b bs ih =>
    obtain ⟨s, tr, ok, t, rfl, run, same⟩ := realizable lsr b B n q
    cases ok with
    | false => exact ⟨_, _, .timeout run same⟩
    | true =>
      obtain ⟨last, out, rest⟩ := ih (n + (samples tr).length) t.sent
      exact ⟨last, out, .step run same rest⟩

/-- A timeout queues exactly a proper prefix. The cursor on completion
is obtained from the read counts of the individual runs. -/
def Effect (q : List Nat) (bs : Receipt.Bytes) (last : Option Nat) (out : List Nat) : Prop :=
  match last with
  | some _ => out = q ++ bs.map UInt8.toNat
  | none => ∃ pre b post, bs = pre ++ b :: post ∧ out = q ++ pre.map UInt8.toNat

theorem attempts_exact {q bs last out} (runs : Attempts lsr B n q bs last out) :
    (List.range bs.length).foldlM (fun j _ => poll lsr j B) n = last ∧
    Effect q bs last out := by
  induction runs with
  | done => exact ⟨rfl, by simp [Effect]⟩
  | @timeout n s t tr b bs run same =>
    obtain ⟨_, _, p, e⟩ := putc_exact run same
    refine ⟨?_, [], b, bs, rfl, by simp [(e rfl).2]⟩
    rw [List.length_cons, List.range_succ_eq_map, List.foldlM_cons, p.mp rfl]
    rfl
  | @step n s t tr b bs last q run same tail ih =>
    obtain ⟨p, e, _, _⟩ := putc_exact run same
    obtain ⟨fold, effect⟩ := ih
    constructor
    · rw [List.length_cons, List.range_succ_eq_map, List.foldlM_cons, p.mp rfl,
        Option.bind_eq_bind, Option.bind_some, List.foldlM_map]
      exact fold
    · rw [e rfl] at effect
      cases last with
      | some j => simpa [Effect] using effect
      | none =>
        obtain ⟨pre, x, post, eq, sent⟩ := effect
        exact ⟨b :: pre, x, post, by rw [eq]; rfl, by simpa using sent⟩

/-- No premise about the earlier queue or the outcome of the DONE polls. -/
theorem done_exact {b uart} (checked : ServiceCapstone.check b = some uart)
    (exit : Guest.Exit.check b) (p : ServiceRun.Pair b B lsr) {q last out}
    (runs : Attempts lsr B (p.a.t.reads + p.d.t.reads) q (Receipt.banner true) last out) :
    observe p = last.map (fun j => (uart, 33, j)) ∧
    Effect q (Receipt.banner true) last out := by
  obtain ⟨fold, effect⟩ := attempts_exact runs
  rw [show (Receipt.banner true).length = 15 from rfl] at fold
  rw [observe_exact checked exit, fold]
  exact ⟨rfl, effect⟩

end FormLang.Architecture.ServicePlatformUart
