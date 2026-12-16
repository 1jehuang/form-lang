import FormLang.Stage2.LogicParserGuestEntry
import FormLang.Stage2.LogicParserGuestMarkers

/-! From the first command of the actual program to the two raw tapes.
The interner is initialized once, not once per slice. No assumption is
made about a terminal status, control path, token contents or parser result
in the forward construction. -/
namespace FormLang.Stage2.LogicParserGuest
open LogicSource (Bytes Lex Tokens)
open SelfHost SelfHost.Stage1
open Tactics (reset reset_run)

variable {s r t u : St} {a : Names} {goal script text : Bytes} {gs ts : List Raw}

theorem Started.ready (h : Started s text) : Ready s (fun _ => 0) := by
  refine ⟨⟨_,by rw [h.heap]; exact Pool.initial h.root⟩,?_,?_,?_,?_,h.status⟩ <;>
    simp [h.heap,h.pc,h.tok]

/-- One successful LF transition. `script` is completely arbitrary and
may itself contain LF. -/
structure Half (s : St) (goal script : Bytes) (a : Names) (gs : List Raw) : Prop where
  between : Between s a gs
  claim : RawLex goal gs
  pc : s.regs R.pc = 524288 + goal.length + 1
  input : At s.mem (s.regs R.pc) (script ++ [0])

theorem Started.first (h : Started s (goal ++ 10 :: script)) (g : Slice goal)
    (bound : goal.length + 1 + script.length ≤ 262144) :
    (Failed B.lex s ∧ ∀ xs, ¬Lex goal xs) ∨
      ∃ t a gs, Run B.lex s B.lex t ∧ Half t goal script a gs := by
  have data : At s.mem (s.regs R.pc) ((goal ++ [10]) ++ (script ++ [0])) := by
    rw [h.pc]; simpa only [List.append_assoc,List.cons_append,List.nil_append] using h.input
  obtain ⟨first,second⟩ := At_append.mp data
  have base := h.pc
  rcases scan h.ready (by decide : 10 ≤ 32) g first (by omega) with bad | ⟨t,a,gs,path,d,raw⟩
  · exact .inl bad
  have cursor := d.pc
  have low := h.ready.tok
  have marker : t.mem (t.regs R.pc) = 10 := by
    rw [cursor,d.frame _ (by omega) (by omega)]
    exact (At_cons.mp (At_append.mp first).2).1
  have pending : t.mem 5001 = 0 := by rw [d.frame _ (by decide) (by omega),h.separator]
  obtain ⟨u,step,sep⟩ := LogicParserGuest.separator d.ready (by omega) marker pending
  have start := d.ready.tok
  refine .inr ⟨u,a,gs,path.trans step,sep.tape d h.tok,raw,by rw [sep.pc,cursor,base],?_⟩
  rw [sep.pc,cursor,Nat.add_assoc]
  rw [List.length_append,List.length_singleton] at second
  exact At_frame second fun i lo hi => by
    rw [List.length_append,List.length_singleton] at hi
    rw [sep.frame _ (by omega) (by omega),d.frame _ (by omega) (by omega)]

/-- The cursor `t` is just before the last NUL store. Its actual two
instructions to `B.streams` are given by `Lexed.run`. -/
structure Lexed (s t : St) (goal script : Bytes) (a : Names) (gs ts : List Raw) : Prop where
  path : Run B.entry s B.end_text t
  claim : RawLex goal gs
  proof : RawLex script ts
  streams : Streams (reset t) a gs ts
  size : goal.length + 1 + script.length ≤ 262144
  pc : t.regs R.pc = 524288 + goal.length + 1 + script.length
  tok : t.regs R.tok = 2600000 + gs.length + 1 + ts.length
  heap : t.regs R.heap ≤ 3000000 + 5 * (goal.length + 1 + script.length)

theorem Lexed.run (h : Lexed s t goal script a gs ts) : Run B.entry s B.streams (reset t) :=
  h.path.trans (reset_run t)

theorem Half.second (h : Half r goal script a gs) (path : Run B.entry s B.lex r)
    (sc : Slice script) (bound : goal.length + 1 + script.length ≤ 262144) :
    (Failed B.entry s ∧ ∀ ys, ¬Lex script ys) ∨
      ∃ t b ts, Lexed s t goal script b gs ts := by
  have cursor := h.pc
  rcases scan h.between.ready (by decide : 0 ≤ 32) sc h.input (by omega) with
    ⟨bad,no⟩ | ⟨t,b,ts,run,d,raw⟩
  · exact .inl ⟨bad.before path,no⟩
  have pc := d.pc
  have le : t.regs R.pc ≤ 786432 := by omega
  have nul : t.mem (t.regs R.pc) = 0 := by
    have start := h.between.ready.tok
    rw [pc,d.frame _ (by omega) (by omega)]
    exact (At_cons.mp (At_append.mp h.input).2).1
  refine .inr ⟨fetched t,b,ts,path.trans (run.trans (dispatch_nul le nul)),h.claim,raw,
    h.between.seal d le,bound,by change t.regs R.pc = _; omega,?_,?_⟩
  · change t.regs R.tok = _; rw [d.tok,h.between.tok]
  · change t.regs R.heap ≤ _; have := d.ready.space; omega

/-- All inputs with exactly one separator and one final NUL. Immediate
failure implies at least one genuinely unlexable slice, not conversely. -/
theorem lexer_outcome (data : At s.mem 524288 ((goal ++ 10 :: script) ++ [0]))
    (g : Slice goal) (sc : Slice script) (bound : goal.length + 1 + script.length ≤ 262144) :
    (Failed B.entry s ∧ ((∀ xs, ¬Lex goal xs) ∨ (∀ ys, ¬Lex script ys))) ∨
      ∃ t a gs ts, Lexed s t goal script a gs ts := by
  obtain ⟨r,start,h⟩ := entry data
  rcases h.first g bound with ⟨bad,no⟩ | ⟨u,a,gs,run,half⟩
  · exact .inl ⟨bad.before start,.inl no⟩
  rcases half.second (start.trans run) sc bound with ⟨bad,no⟩ | ⟨t,b,ts,out⟩
  · exact .inl ⟨bad,.inr no⟩
  exact .inr ⟨t,b,gs,ts,out⟩

theorem slice_of_lex {xs} (lex : Lex text xs) : Slice text := by
  intro c mem; have := lex.stripped c mem; omega

/-- Strict lexical success alone constructs the path, without any parser
assumption. The token tapes are exact, including repetitions and order. -/
theorem execute_lexer {xs ys : Tokens} (data : At s.mem 524288 ((goal ++ 10 :: script) ++ [0]))
    (bound : goal.length + 1 + script.length ≤ 262144)
    (g : LogicSource.lex goal = some xs) (sc : LogicSource.lex script = some ys) :
    ∃ t a, Lexed s t goal script a (xs.map Raw.good) (ys.map Raw.good) := by
  have gl := LogicSource.lex_iff.mp g
  have sl := LogicSource.lex_iff.mp sc
  rcases lexer_outcome data (slice_of_lex gl) (slice_of_lex sl) bound with
    ⟨_,no | no⟩ | ⟨t,a,gs,ts,h⟩
  · exact (no _ gl).elim
  · exact (no _ sl).elim
  obtain rfl := h.claim.iff.mp g
  obtain rfl := h.proof.iff.mp sc
  exact ⟨t,a,h⟩

end FormLang.Stage2.LogicParserGuest
