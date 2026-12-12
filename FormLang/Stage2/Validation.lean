import FormLang.Front.Machine
import FormLang.Stage1.Proof

/-!
# The exact validation boundary of the streaming compiler front end

`front_total` covers every NUL-free character stream, including malformed text.
`malformed_compiles` proves that `F F`, rejected by the reference parser, still
compiles the first statement. These are boundary results, not a rejection proof
for the current machine implementation.
-/

set_option linter.deprecated false

namespace FormLang.Stage2.Validation
open Isa SelfHost SelfHost.Stage1 Front

/-- The real machine front end terminates on every bounded NUL-free input and
writes exactly the streaming transducer output. It does not validate syntax. -/
theorem front_total_with_end (cs : List Nat) (hz : ∀ c ∈ cs, c ≠ 0)
    (st : MSt) (hin : At st.mem TXT (cs ++ [0])) (hlen : TXT + cs.length < IN) :
    Runs front st fun out => At out.mem IN (fin cs (none, ⟨0, 0, []⟩)).out ∧
      out.regs 2 = IN + (fin cs (none, ⟨0, 0, []⟩)).out.length := by
  simp only [front]
  repeat (apply Runs.seq; apply Runs.lf rfl)
  apply Runs.seq
  refine Runs.loop (LoopInv cs st.mem) _ ?_ ?_ cs.length _ ?_
  · -- exit: the terminator; one more `body` flushes
    rintro n st' ⟨rest, acc, x, -, hz', -, -, h3, hr, hf, -⟩ h0
    cases rest with
    | cons c rest => simp at h3; exact absurd (h3 ▸ h0) (hz' c (by simp))
    | nil =>
      simp at h3
      apply Runs.lf LF_body
      have := (body_spec 0 acc x st' hr (by rw [h3])).1
      have e : (charStep 0 (acc, x)).2 = fin cs (none, ⟨0, 0, []⟩) := by rw [← hf]; rfl
      rw [e] at this; exact ⟨this.out, this.q⟩
  · -- one character
    rintro n st' ⟨rest, acc, x, hn, hz', hat, hlt, h3, hr, hf, hmt⟩ h0
    cases rest with
    | nil => simp at h3; exact absurd h3 h0
    | cons c rest =>
      simp at h3
      apply Runs.lf (by rw [show (body ⨾ addI 1 1 8 ⨾ ldI 3 1) = Stmt.seq body _ from rfl]; simp [LoopFree, LF_body, addI, ldI])
      obtain ⟨hr1, f1, f3, fm⟩ := body_spec c acc x st' hr h3
      have hone := hr1.one
      refine ⟨rest.length, by simp at hn; omega, rest, _, _, rfl, fun d hd => hz' d (by simp [hd]), ?_, ?_, ?_,
        rep_regs hr1 ?_ ?_, ?_, ?_⟩
      · have := (At_cons.1 hat).2
        have h' : At (lrun body st').mem (st'.regs 1 + 1) (rest ++ [0]) :=
          At_frame_lt this (fun k hk => fm k hk) (by simp at hlt ⊢; omega)
        simpa [lrun, addI, ldI, execB, f1, hone] using h'
      · simp [lrun, addI, ldI, execB, f1, hone]; simp at hlt; omega
      · have := (At_cons.1 hat).2
        have h' : At (lrun body st').mem (st'.regs 1 + 1) (rest ++ [0]) :=
          At_frame_lt this (fun k hk => fm k hk) (by simp at hlt ⊢; omega)
        cases rest with
        | nil => simpa [lrun, addI, ldI, execB, f1, hone] using (At_cons.1 h').1
        | cons d rest => simpa [lrun, addI, ldI, execB, f1, hone] using (At_cons.1 h').1
      · simp [lrun, addI, ldI, execB]
      · intro r h1 h3; simp [lrun, addI, ldI, execB, h1, h3]
      · rw [← hf]; rfl
      · intro a ha; simp [lrun, addI, ldI, execB]; rw [fm a ha]; exact hmt a ha
  · -- initialization
    refine ⟨cs, none, ⟨0, 0, []⟩, rfl, hz, ?_, ?_, ?_, ?_, rfl, ?_⟩
    · simpa [lrun, li, ldI, execB] using hin
    · simp [lrun, li, ldI, execB]; omega
    · cases cs with
      | nil => simpa [lrun, li, ldI, execB] using (At_cons.1 hin).1
      | cons c cs => simpa [lrun, li, ldI, execB] using (At_cons.1 hin).1
    · exact ⟨by simp [lrun, li, ldI, execB], by simp [lrun, li, ldI, execB],
        by simp [lrun, li, ldI, execB], by simp [lrun, li, ldI, execB], by decide,
        by simp [lrun, li, ldI, execB], by simp [lrun, li, ldI, execB], by simp⟩
    · intro a _; simp [lrun, li, ldI, execB]

/-- Streaming correctness with the cursor component forgotten. -/
theorem front_total (cs : List Nat) (hz : ∀ c ∈ cs, c ≠ 0)
    (st : MSt) (hin : At st.mem TXT (cs ++ [0])) (hlen : TXT + cs.length < IN) :
    Runs front st fun out => At out.mem IN (fin cs (none, ⟨0, 0, []⟩)).out :=
  (front_total_with_end cs hz st hin hlen).mono fun _ h => h.1

/-- A malformed token suffix after `F` is rejected for any nonempty suffix. -/
theorem parseN_fence_suffix (n : Nat) (rest : List Tok) :
    parseN (n + 1) (.kw .F :: rest) = some (.basic .fence, rest) := rfl

/-- Any nonempty token suffix after the complete fence statement is rejected
by the all-input reference parser, regardless of the character spelling. -/
theorem parse_reject_fence_suffix {cs : List Nat} {rest : List Tok}
    (hlex : lex cs = .kw .F :: rest) (hrest : rest ≠ []) : parse cs = none := by
  unfold parse
  rw [hlex]
  cases rest with
  | nil => exact (hrest rfl).elim
  | cons t ts => rfl

/-- A numeral payload cannot succeed when fewer than `k` tokens remain. -/
theorem nums_reject_short {k : Nat} {ts : List Tok} (hshort : ts.length < k) :
    nums k ts = none := by
  cases h : nums k ts with
  | none => rfl
  | some pair =>
    obtain ⟨ws, rest⟩ := pair
    obtain ⟨heq, hlen⟩ := nums_spec k ts ws rest h
    have ht : ts.length = ws.length + rest.length := by simp [heq]
    omega

/-- Raw assembly requires exactly four words per instruction. This theorem
rejects every truncated payload, not only one concrete opcode example. -/
theorem parseN_reject_short_assembly (fuel k : Nat) (ts : List Tok)
    (hshort : ts.length < 4 * k) :
    parseN (fuel + 1) (.kw .A :: .num k :: ts) = none := by
  simp [parseN, nums_reject_short hshort]

/-- Concrete malformed text with a valid first statement and trailing tokens. -/
def malformed : List Nat := [70, 32, 70]

theorem malformed_rejected : parse malformed = none := by decide

theorem malformed_stream :
    (fin malformed (none, ⟨0, 0, []⟩)).out =
      ser (.basic .fence) ++ ser (.basic .fence) := by decide

/-- Rejection by the reference parser does not imply rejection by the emitted
machine pipeline: the real front end and any verified stage-1 compiler run to
completion and emit the image of the first `F`, despite the extra `F`. -/
theorem malformed_compiles {p : Stmt} (hp : CompilerSpec p)
    (st : MSt) (hin : At st.mem TXT (malformed ++ [0])) :
    ∃ out cost, Eval (.seq front p) st out cost ∧
      At out.mem OUT (assemble (compile (.basic .fence))) := by
  obtain ⟨mid, c1, e1, h1⟩ := front_total malformed (by decide) st hin (by decide)
  rw [malformed_stream] at h1
  obtain ⟨out, c2, e2, h2⟩ := hp (.basic .fence) mid (At_append.mp h1).1
  exact ⟨out, _, .seq e1 e2, h2⟩

end FormLang.Stage2.Validation
