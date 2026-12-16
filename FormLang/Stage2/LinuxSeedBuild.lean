import FormLang.Stage2.LinuxSeed
import FormLang.Stage2.NamedControl

/-! Bind Linux seed entries to the **source-derived** ISA images. Scope:
standalone ASCII Sys or scalar named-control bootstrap sources, with no
imports, vectors or proof declarations. The named assembler is the verified
algorithm model. The fetched production compiler starts at the corresponding
Sys input and stops on reaching its backend, not at an x86 or RV64 halt. -/
namespace FormLang.Stage2.LinuxSeed
open Isa SelfHost

/-- The slot and path are checked against the entire module list in host.txt.
`named` distinguishes a named-control file from a direct Sys program. -/
structure Source where
  slot : Nat
  path : String
  text : String
  named : Bool

def Source.raw (s : Source) := s.text.toList.map Char.toNat

/-- Direct Sys inputs use the same LF/comment normalization as the affine
checker. Named sources go through the byte lexer, which handles comments. -/
def Source.stripped (s : Source) : List Nat :=
  let clean := (s.raw.splitOn 10).map fun line =>
    let body := line.takeWhile (· != 35)
    ((body.dropWhile (· ≤ 32)).reverse.dropWhile (· ≤ 32)).reverse
  List.intercalate [10] (clean.filter (!·.isEmpty))

private def validToken : Front.Tok → Bool
  | .kw _ => true
  | .num n => decide (n < 2^64)

private theorem validTokens (xs) :
    (Front.lex xs).all validToken = true ↔ Validated.WordsFit xs := by
  rw [List.all_eq_true]
  constructor
  · intro ok n hn; exact of_decide_eq_true (ok (.num n) hn)
  · intro ok t ht
    cases t with
    | kw => rfl
    | num n => exact decide_eq_true (ok n ht)

private def ascii (xs : List Nat) : Bool :=
  decide (0 < xs.length ∧ xs.length ≤ Resource.maxText) &&
    xs.all (fun c => decide (0 < c ∧ c ≤ 127))

private theorem ascii_iff (xs) : ascii xs = true ↔ NamedParse.Span xs := by
  simp only [ascii, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, NamedParse.Span,
    and_assoc]
  rfl

/-- Compile independently of the ELF. Never inspect the seed for source
kind, module names, jump targets or function lengths. -/
def Source.build (s : Source) : Option Module :=
  if s.named then (NamedControl.compile s.raw).map (Module.mk s.slot)
  else
    let xs := s.stripped
    if ascii s.raw && ascii xs && (Front.lex xs).all validToken then
      (Front.parse xs).map fun p => ⟨s.slot, compile p⟩
    else none

def Source.Produces (s : Source) (m : Module) : Prop :=
  m.slot = s.slot ∧
    if s.named then ∃ p, NamedControl.Admitted s.raw p ∧ m.code = p.code
    else NamedParse.Span s.raw ∧ NamedParse.Span s.stripped ∧ Validated.WordsFit s.stripped ∧
      ∃ p, Front.parse s.stripped = some p ∧ m.code = compile p

theorem Source.build_iff {s m} : Source.build s = some m ↔ s.Produces m := by
  unfold build Produces
  split
  · simp only [Option.map_eq_some_iff, NamedControl.compile_iff]
    constructor
    · rintro ⟨_, ⟨p, ok, rfl⟩, rfl⟩; exact ⟨rfl, p, ok, rfl⟩
    · rintro ⟨slot, p, ok, code⟩; exact ⟨_, ⟨p, ok, rfl⟩, by rw [← slot, ← code]⟩
  · simp only [Option.ite_none_right_eq_some, Bool.and_eq_true, ascii_iff, validTokens,
      Option.map_eq_some_iff]
    constructor
    · rintro ⟨⟨⟨raw, xs⟩, words⟩, p, parse, rfl⟩; exact ⟨rfl,raw,xs,words,p,parse,rfl⟩
    · rintro ⟨slot, raw, xs, words, p, parse, code⟩
      exact ⟨⟨⟨raw,xs⟩,words⟩,p,parse,by rw [← slot, ← code]⟩

/-- Bytes presented to the production Form compiler, after any named
assembly. The actual stage image below is read from its output cursor. -/
def Source.Text (s : Source) (xs : List Nat) : Prop :=
  if s.named then NamedControl.translate s.raw = some xs else xs = s.stripped

private theorem Source.Produces.input {s m} (made : Source.Produces s m) :
    ∃ xs p, s.Text xs ∧ Front.parse xs = some p ∧ Validated.WordsFit xs ∧ m.code = compile p ∧
      (∀ c ∈ xs, c ≠ 0) ∧ xs.length ≤ Resource.maxText := by
  have ok := made.2
  unfold Text
  split at ok
  · rename_i named
    obtain ⟨p, admitted, eq⟩ := ok
    refine ⟨NamedScalar.sysA p.code, .asm p.code, ?_, NamedScalar.parse_sysA _,
      NamedControl.sysA_words admitted.lowered, eq, ?_, admitted.2.output⟩
    · rw [ite_eq_left named]; exact NamedControl.translate_iff.mpr ⟨p,admitted,rfl⟩
    · obtain ⟨data, file, codes, input⟩ := NamedScalar.framed admitted.2.output
      rw [← codes]
      exact (NativeBootstrap.load_text input ⟨fun _ => 0, fun _ => 0⟩).2.1
  · rename_i sys
    obtain ⟨_, span, words, p, parse, eq⟩ := ok
    exact ⟨s.stripped, p, by rw [ite_eq_right sys], parse, words, eq,
      fun c hc => Nat.ne_of_gt (span.2.2 c hc).1, span.2.1⟩

/-- The fetched compiler reaches the translation boundary for every such
source from arbitrary initial RAM after text loading. Its dumped ISA bytes
are precisely the recovered stage file, not merely the right length. -/
theorem Source.Produces.fetched {s m} (made : Source.Produces s m) :
    ∃ xs, s.Text xs ∧ ∀ compiler : MSt,
      let start := { compiler with mem := loadImg compiler.mem Front.TXT (xs ++ [0]) }
      ∃ out c, NativeBootstrap.FetchRun start NativeBootstrap.entryPC out c ∧
        out.mem LENW = OUT + 4*m.code.length ∧ At out.mem OUT (assemble m.code) ∧
        Artifact.dump out.mem (out.mem LENW - OUT) = m.stage := by
  obtain ⟨xs,p,text,parse,words,eq,nz,len⟩ := made.input
  refine ⟨xs,text,?_⟩
  intro compiler start
  have input : NativeBootstrap.Loaded xs start := by
    refine ⟨nz,len,?_⟩
    intro i hi; simp at hi; simp [start, loadImg, hi]
  obtain ⟨out,c,run,data,stop,_⟩ := NativeBootstrap.accepted input parse words
  rw [← eq] at data stop
  refine ⟨out,c,StepsF.of_steps (fetchW_load _ _ _) run, by rw [stop,assemble_length],data,?_⟩
  rw [stop, Nat.add_sub_cancel_left, Artifact.dump_exact data]; rfl

/-- Ordered coverage, with neither a missing source nor a leftover module. -/
def Built : List Source → List Module → Prop
  | [], [] => True
  | s :: ss, m :: ms => s.Produces m ∧ Built ss ms
  | _, _ => False

theorem built_iff {ss : List Source} {ms} : ss.mapM Source.build = some ms ↔ Built ss ms := by
  induction ss generalizing ms with
  | nil => cases ms <;> simp [Built]
  | cons s ss ih =>
    rw [List.mapM_cons]
    cases ms <;> simp [bind, pure, Option.bind_eq_some_iff, Source.build_iff, ih, Built]

theorem Built.slots {ss ms} (h : Built ss ms) : ms.map Module.slot = ss.map Source.slot := by
  induction ss generalizing ms with
  | nil => cases ms <;> first | rfl | contradiction
  | cons s ss ih =>
    cases ms with
    | nil => contradiction
    | cons m ms => rw [Built] at h; rw [List.map_cons, List.map_cons, h.1.1, ih h.2]

theorem Built.member_iff {ss ms} (h : Built ss ms) (m : Module) :
    m ∈ ms ↔ ∃ s ∈ ss, s.Produces m := by
  induction ss generalizing ms with
  | nil => cases ms <;> first | contradiction | simp
  | cons s ss ih =>
    cases ms with
    | nil => contradiction
    | cons n ms =>
      rw [Built] at h
      have uniq : s.Produces m ↔ m = n := by
        rw [← Source.build_iff, Source.build_iff.mpr h.1, Option.some.injEq, eq_comm]
      simp only [List.mem_cons, ih h.2]
      constructor
      · rintro (eq | ⟨src,hs,made⟩)
        · exact ⟨s,.inl rfl,uniq.mpr eq⟩
        · exact ⟨src,.inr hs,made⟩
      · rintro ⟨src,rfl | hs,made⟩
        · exact .inl (uniq.mp made)
        · exact .inr ⟨src,hs,made⟩

theorem Built.produces {ss ms s} (h : Built ss ms) (mem : s ∈ ss) :
    ∃ m ∈ ms, Source.Produces s m := by
  induction ss generalizing ms with
  | nil => contradiction
  | cons t ts ih =>
    cases ms with
    | nil => contradiction
    | cons m ms =>
      rw [Built] at h
      rcases List.mem_cons.mp mem with rfl | inTail
      · exact ⟨m,.head _,h.1⟩
      obtain ⟨n, hn, made⟩ := ih h.2 inTail
      exact ⟨n,.tail _ hn,made⟩

end FormLang.Stage2.LinuxSeed
