import FormLang.Stage2.LogicParserGuestWindow

/-! Recover both slices from an arbitrary valid driver's payload. Valid
jobs bound the window and exclude embedded NUL, but do *not* assert the
number of LFs. No other lexical or parser-side checks are assumed. -/
namespace FormLang.Stage2.LogicParserGuest
open LogicSource (Bytes)
open SelfHost SelfHost.Stage1
open Tactics (reset)
open ProofDriver ProofJobs

variable {s t u : St} {a : Names} {goal script text : Bytes} {gs : List Raw}

private theorem line_split (nz : 0 ∉ text) :
    Slice text ∨ ∃ pre post, text = pre ++ 10 :: post ∧ Slice pre := by
  induction text with
  | nil => exact .inl (by simp [Slice])
  | cons c cs ih =>
    have nonzero : c ≠ 0 := fun eq => nz (by rw [eq]; exact .head _)
    by_cases lf : c = 10
    · subst c; exact .inr ⟨[],cs,rfl,by simp [Slice]⟩
    have extend {ds} (h : Slice ds) : Slice (c :: ds) := by
      intro d mem
      rcases List.mem_cons.mp mem with rfl | rest
      · exact ⟨nonzero,lf⟩
      · exact h d rest
    rcases ih (fun mem => nz (.tail _ mem)) with single | ⟨pre,post,rfl,line⟩
    · exact .inl (extend single)
    · exact .inr ⟨c :: pre,post,rfl,extend line⟩

private theorem split_unique {g sc : Bytes} (left : Slice g) (right : Slice sc)
    (eq : g ++ 10 :: sc = goal ++ 10 :: script) : g = goal ∧ sc = script := by
  induction g generalizing goal with
  | nil =>
    cases goal with
    | nil => exact ⟨rfl,(List.cons.inj eq).2⟩
    | cons x xs =>
      have bad := (List.cons.inj eq).2
      exact ((right 10 (by rw [bad]; exact List.mem_append_right _ (.head _))).2 rfl).elim
  | cons c cs ih =>
    cases goal with
    | nil => exact ((left c (.head _)).2 (List.cons.inj eq).1).elim
    | cons x xs =>
      obtain ⟨rfl,tail⟩ := List.cons.inj eq
      obtain ⟨rfl,rfl⟩ := ih (fun _ h => left _ (.tail _ h)) tail
      exact ⟨rfl,rfl⟩

private theorem Started.no_lf (h : Started s text) (line : Slice text) (cap : text.length ≤ 262144) :
    Failed B.lex s := by
  have pc := h.pc
  have low := h.ready.tok
  rcases scan h.ready (by decide : 0 ≤ 32) line (by rw [pc]; exact h.input) (by omega) with
    ⟨bad,_⟩ | ⟨r,_,_,path,d,_⟩
  · exact bad
  have cursor := d.pc
  apply Failed.before _ path
  apply missing_lf d.ready (by omega)
  · rw [cursor,d.frame _ (by omega) (by omega),pc]
    exact (At_cons.mp (At_append.mp h.input).2).1
  · rw [d.frame _ (by decide) (by omega),h.separator]

private theorem Half.second_lf {pre post : Bytes} (h : Half s goal (pre ++ 10 :: post) a gs)
    (line : Slice pre) (cap : goal.length + 1 + (pre ++ 10 :: post).length ≤ 262144) :
    Failed B.lex s := by
  have pc := h.pc
  have low := h.between.ready.tok
  have input : At s.mem (s.regs R.pc) (pre ++ [10]) := by
    refine ((At_append (ys := post ++ [0])).mp ?_).1
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using h.input
  rw [List.length_append,List.length_cons] at cap
  rcases scan h.between.ready (by decide : 10 ≤ 32) line input (by omega) with
    ⟨bad,_⟩ | ⟨r,_,_,path,d,_⟩
  · exact bad
  have cursor := d.pc
  apply Failed.before _ path
  apply duplicate_lf d.ready (by omega)
  · rw [cursor,d.frame _ (by omega) (by omega)]
    exact (At_cons.mp (At_append.mp input).2).1
  · rw [d.frame _ (by decide) (by omega),h.between.saved]; omega

/-- Total on arbitrary bounded, NUL-free packets. Rejecting paths include
malformed bytes and missing or repeated LF, with publication length zero. -/
theorem packet_outcome (data : At s.mem 524288 (text ++ [0]))
    (cap : text.length ≤ 262144) (nz : 0 ∉ text) :
    Failed B.entry s ∨ ∃ goal script t a gs ts, text = goal ++ 10 :: script ∧
      Slice goal ∧ Slice script ∧ Lexed s t goal script a gs ts := by
  obtain ⟨r,start,h⟩ := entry data
  rcases line_split nz with line | ⟨goal,script,rfl,g⟩
  · exact .inl ((h.no_lf line cap).before start)
  rw [List.length_append,List.length_cons] at cap
  have bound : goal.length + 1 + script.length ≤ 262144 := by omega
  rcases h.first g bound with ⟨bad,_⟩ | ⟨t,a,gs,run,half⟩
  · exact .inl (bad.before start)
  have clean : 0 ∉ script := fun hit => nz (List.mem_append_right _ (.tail _ hit))
  rcases line_split clean with sc | ⟨pre,post,rfl,again⟩
  · rcases half.second (start.trans run) sc bound with ⟨bad,_⟩ | ⟨v,b,ts,out⟩
    · exact .inl bad
    · exact .inr ⟨goal,script,v,b,gs,ts,rfl,g,sc,out⟩
  · exact .inl ((half.second_lf again bound).before (start.trans run))

/-- Sound for *every* terminating successful path, not just an exhibited
execution on already lexable input. The actual parser suffix is retained. -/
theorem Success.packet (ok : Success B.entry s u) (data : At s.mem 524288 (text ++ [0]))
    (cap : text.length ≤ 262144) (nz : 0 ∉ text) :
    ∃ goal script t a gs ts, text = goal ++ 10 :: script ∧ Slice goal ∧ Slice script ∧
      Lexed s t goal script a gs ts ∧ Success B.streams (reset t) u := by
  obtain ⟨goal,script,v,b,gs,ts,layout,g,sc,out⟩ :=
    (packet_outcome data cap nz).resolve_left ok.not_failed
  exact ⟨goal,script,v,b,gs,ts,layout,g,sc,out,ok.after out.run⟩

/-- With a designated LF, the two recovered slices are the designated ones.
In particular no extracted script can be a proper suffix after another LF. -/
theorem Success.lexer (ok : Success B.entry s u)
    (data : At s.mem 524288 ((goal ++ 10 :: script) ++ [0]))
    (bound : goal.length + 1 + script.length ≤ 262144) (nz : 0 ∉ goal ++ 10 :: script) :
    ∃ t a gs ts, Lexed s t goal script a gs ts ∧ Success B.streams (reset t) u := by
  have cap : (goal ++ 10 :: script).length ≤ 262144 := by simp only [List.length_append,List.length_cons]; omega
  obtain ⟨g,sc,t,a,gs,ts,eq,left,right,out,rest⟩ := ok.packet data cap nz
  obtain ⟨rfl,rfl⟩ := split_unique left right eq.symm
  exact ⟨t,a,gs,ts,out,rest⟩

theorem packet_bounds {j : Job} {large : Bool} (kind : j.kind = 4) (ok : j.valid large = true) :
    j.text.length ≤ 262144 ∧ 0 ∉ j.text := by
  simp only [Job.valid,Bool.and_eq_true,decide_eq_true_eq] at ok
  have len := ok.1.1.2.2.2.2.2.2
  refine ⟨by simpa [kind] using len,fun hit => ?_⟩
  have := List.all_eq_true.mp ok.2 0 hit; contradiction

/-- The call, input and output all belong to the same reached driver job. -/
theorem Fetched.lexer {bs : Artifact.Bytes} {h : RAM} {j : Job} {io : Ports} {s t : Isa.MSt}
    (call : Fetched bs h io j s t) (verified : LinuxSeed.verify bs = true)
    (kind : j.kind = 4) (valid : j.valid (large (h 12012)) = true) (pre : precheck h io j = 0) :
    ∃ goal script r a gs ts, j.text = goal ++ 10 :: script ∧ Slice goal ∧ Slice script ∧
      Lexed (NamedScalar.view 23 s) r goal script a gs ts ∧
      Success B.streams (reset r) (NamedScalar.view 23 t) := by
  obtain ⟨data,ok⟩ := call.success verified kind pre
  obtain ⟨cap,nz⟩ := packet_bounds kind valid
  exact ok.packet data cap nz

end FormLang.Stage2.LogicParserGuest
