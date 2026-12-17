import FormLang.Stage2.SimdGuestDecisionHeader
import FormLang.Stage2.ProofDriverMemory

/-! Slot 37 checks the patched payload up to and including the terminal
word. A wide word can leave a copied prefix but never publishes a length. -/
namespace FormLang.Stage2.SimdGuest.Decision
open SelfHost SelfHost.Stage1

/-- Read the relocated ISA and the patched words from the memory at `payload`.
Only the payload is subject to the guest's unsigned 32-bit check. -/
def payloadCheck (m : Memory) (body stop rows : Nat) : Verdict :=
  let payload := ProofDriver.read m body (stop + 1 - body)
  if payload.any (fun w => decide (w > 4294967295)) then .refused .wideWord
  else .accepted (ProofDriver.read m 9000000 (4 * rows)) payload

theorem payloadCheck_refused (m : Memory) (body stop rows : Nat) :
    payloadCheck m body stop rows = .refused .wideWord ↔
      ∃ w ∈ ProofDriver.read m body (stop + 1 - body), w > 4294967295 := by
  simp [payloadCheck, List.any_eq_true]

namespace Payload

/- The test for the end of the payload follows the store. There is no load
on an empty suffix. -/
private def copyAt : List Nat → Cursor
  | [] => B.publish
  | _ :: _ => B.copy

private def put (s : St) (w : Nat) :=
  setReg (setReg (store s (s.regs R.limit) w) R.limit (s.regs R.limit + 1))
    R.body (s.regs R.body + 1)

private theorem copy_one {s : St} {w : Nat} {xs : List Nat}
    (read : s.mem (s.regs R.body) = w) (small : ¬w > 4294967295)
    (last : s.regs R.end = s.regs R.body + xs.length) :
    Run B.copy s (copyAt xs) (put s w) := by
  have miss : ¬s.mem (s.regs R.body) > 4294967295 := by rw [read]; exact small
  refine .no (decide_eq_false miss) (.store (.assign (.assign ?_)))
  change Run (B.copy.drop 4) (put s (s.mem (s.regs R.body))) _ _
  rw [read]
  cases xs with
  | nil =>
    exact .no (decide_eq_false (show ¬s.regs R.body + 1 ≤ s.regs R.end by simp [last])) .refl
  | cons x xs =>
    exact .yes (l := .copy) (decide_eq_true (show s.regs R.body + 1 ≤ s.regs R.end by
      rw [last, List.length_cons]; omega)) .refl

/-- The frame is unconditional, even if a later load discovers a wide word.
Only the path to `publish` needs an output witness. -/
private theorem copy_loop {s : St} {xs : List Nat} (data : At s.mem (s.regs R.body) xs)
    (stop : s.regs R.end + 1 = s.regs R.body + xs.length)
    (sep : s.regs R.end < s.regs R.limit) :
    let wide := xs.any (fun w => decide (w > 4294967295))
    ∃ t, Run (copyAt xs) s (if wide then B.halt else B.publish) t ∧
      (∀ a < s.regs R.limit, t.mem a = s.mem a) ∧
      (wide = false → At t.mem (s.regs R.limit) xs ∧ t.regs R.out = s.regs R.out ∧
        t.regs R.limit = s.regs R.limit + xs.length) := by
  induction xs generalizing s with
  | nil => exact ⟨s, .refl, fun _ _ => rfl, fun _ => ⟨At_nil _ _, rfl, rfl⟩⟩
  | cons w xs ih =>
    obtain ⟨read, tail⟩ := At_cons.mp data
    by_cases bad : w > 4294967295
    · have hit : s.mem (s.regs R.body) > 4294967295 := by rw [read]; exact bad
      simp only [List.any_cons, decide_eq_true bad, Bool.true_or, ite_true]
      exact ⟨s, .yes (l := .halt) (decide_eq_true hit) .refl, fun _ _ => rfl,
        fun h => by contradiction⟩
    simp only [List.any_cons, decide_eq_false bad, Bool.false_or]
    rw [List.length_cons] at stop
    have step := copy_one (xs := xs) read bad (by omega)
    have rest : At (put s w).mem ((put s w).regs R.body) xs :=
      At_upd_out (a := s.regs R.body + 1) (k := s.regs R.limit) (v := w) tail (.inr (by omega))
    obtain ⟨t, path, frame, copied⟩ := ih rest
      (show s.regs R.end + 1 = s.regs R.body + 1 + xs.length by omega) (Nat.lt_succ_of_lt sep)
    refine ⟨t, step.trans path, fun a lt => (frame a (Nat.lt_succ_of_lt lt)).trans
      (ite_eq_right (Nat.ne_of_lt lt)), ?_⟩
    intro good
    obtain ⟨suffix, out, limit⟩ := copied good
    refine ⟨At_cons.mpr ⟨(frame _ (Nat.lt_succ_self _)).trans (ite_eq_left rfl), suffix⟩, out, ?_⟩
    rw [List.length_cons]
    exact limit.trans (show s.regs R.limit + 1 + xs.length = _ by omega)

private theorem publish {s : St} {isa code : List Nat} (data : At s.mem 9000000 (isa ++ code))
    (out : s.regs R.out = 9000000 + isa.length)
    (total : s.regs R.limit = 9000000 + (isa.length + code.length))
    (status : s.mem 524286 = 0) (image : 8 ≤ isa.length ∧ isa.length ≤ 65536 ∧ isa.length % 4 = 0)
    (size : 2 ≤ code.length ∧ code.length ≤ 241664) (words : ∀ w ∈ code, w < 2^32) :
    Completes B.publish s (.accepted isa code) := by
  let t := store (store s 524285 isa.length) 524287 (isa.length + code.length)
  refine ⟨t, ?_, show Posted isa code t.mem from ⟨?_, rfl, status, rfl, image, size, words⟩⟩
  · refine .store (.store (.label ?_))
    change Run B.halt (store (store s 524285 (s.regs R.out - 9000000)) 524287
      (s.regs R.limit - 9000000)) B.halt t
    rw [out, total, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]
    exact .refl
  · exact At_upd_out (At_upd_out data (.inl (by decide))) (.inl (by decide))

end Payload

/-- Starting after relocation, the bottom-tested copy either halts with all
three status cells clear or posts exactly the two spans read at entry. -/
theorem payload_path (s : St) (l : Layout) (rows : Nat) (b : Bounds l) (lo : 1 < rows)
    (hi : 4 * rows ≤ 65536) (body : s.regs R.body = l.body) (stop : s.regs R.end = l.stop)
    (out : s.regs R.out = 9000000 + 4 * rows) (clear : Clear s.mem) :
    Completes B.payload s (payloadCheck s.mem l.body l.stop rows) := by
  let isa := ProofDriver.read s.mem 9000000 (4 * rows)
  let code := ProofDriver.read s.mem l.body (l.stop + 1 - l.body)
  let u := setReg s R.limit (s.regs R.out)
  have live := b.live
  have size : 2 ≤ code.length ∧ code.length ≤ 241664 := by
    have := b.capacity
    simp only [code, ProofDriver.read_length]; omega
  have enter : Run B.payload s (Payload.copyAt code) u := by
    cases h : code with
    | nil => simp [h] at size
    | cons x xs => exact .assign (.label .refl)
  have src : At u.mem (u.regs R.body) code := by
    change At s.mem (s.regs R.body) code
    rw [body]; exact ProofDriver.read_at
  have last : u.regs R.end + 1 = u.regs R.body + code.length := by
    change s.regs R.end + 1 = s.regs R.body + code.length
    simp only [stop, body, code, ProofDriver.read_length]; omega
  have sep : u.regs R.end < u.regs R.limit := by
    change s.regs R.end < s.regs R.out
    have := b.high
    omega
  have place : u.regs R.limit = 9000000 + isa.length := by
    rw [show isa.length = 4 * rows from ProofDriver.read_length]; exact out
  obtain ⟨t, path, frame, copied⟩ := Payload.copy_loop src last sep
  have kept : Clear t.mem := clear.frame fun a le => frame a (by rw [place]; omega)
  dsimp only [payloadCheck]
  split
  · rename_i bad
    rw [ite_eq_left bad] at path
    exact ⟨t, enter.trans path, kept⟩
  · rename_i good
    rw [ite_eq_right good] at path
    have narrow := Bool.eq_false_iff.mpr good
    obtain ⟨suffix, same, limit⟩ := copied narrow
    have data : At t.mem 9000000 (isa ++ code) := by
      rw [At_append, ← place]
      have original : At s.mem 9000000 isa := ProofDriver.read_at
      exact ⟨At_frame original fun a _ lt => frame a (by rw [place]; exact lt), suffix⟩
    rw [place, Nat.add_assoc] at limit
    apply Completes.pre (enter.trans path)
    refine Payload.publish data (same.trans place) limit kept.2.1 ?_ size ?_
    · simp only [ProofDriver.read_length]; omega
    · intro w mem
      have bound : ¬w > 4294967295 :=
        fun bad => List.any_eq_false.mp narrow w mem (decide_eq_true bad)
      omega

end FormLang.Stage2.SimdGuest.Decision
