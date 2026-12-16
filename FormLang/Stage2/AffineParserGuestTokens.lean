import FormLang.Stage2.AffineParserGuestScan

/-! Complete tokenization of the staged line. Each grammar constructor
corresponds to a real path back to `scan` or to `declaration`. The scratch
writes are restricted to the exact pairs used on this path. -/
namespace FormLang.Stage2.AffineParserGuest
open AffineSource SelfHost SelfHost.Stage1

namespace Scan
variable {s : St} {c : Nat} {w cs : Token} {ts extra : List Token}

private def advance (s : St) : St :=
  setReg (setReg s R.p (s.regs R.p+1)) R.start (s.regs R.p+1)

private theorem advance_run (s : St) : Run B.advance s B.scan (advance s) :=
  .assign (.assign (.jump .refl))

private theorem separator (h : Bounds s 1) (ch : s.regs R.ch = c)
    (data : s.mem (s.regs R.p) = c) (matchByte : Space c ∧ extra = [] ∨ Mark c ∧ extra = [[c]]) :
    ∃ t, Run B.separator s B.scan t ∧ Scanned s t 1 extra ∧ t.regs R.start = t.regs R.p := by
  rcases matchByte with ⟨sp,rfl⟩ | ⟨mark,rfl⟩
  · unfold Space at sp
    have nz : s.regs R.ch ≠ 0 := by omega
    have space : s.regs R.ch ≤ 32 := by omega
    exact ⟨advance s,.no (decide_eq_false nz) (.yes (decide_eq_true space) (advance_run s)),
      ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,fun _ _ => rfl,.space (show Space (s.mem (s.regs R.p)) by rw [data]; exact sp)⟩,rfl⟩
  · have high : ¬s.regs R.ch ≤ 32 := by unfold Mark at mark; omega
    have nz : s.regs R.ch ≠ 0 := by omega
    let t := setReg {s with mem := pair s (s.regs R.p) (s.regs R.p+1)} R.tok (s.regs R.tok+2)
    have run : Run B.separator s B.advance t := .no (decide_eq_false nz) (.no (decide_eq_false high)
      (.store (.store (.assign (.label .refl)))))
    have one : At s.mem (s.regs R.p) [c] := At_cons.mpr ⟨data,At_nil _ _⟩
    exact ⟨advance t, run.trans (advance_run t),
      written h one (by simp) (.inr ⟨c,mark,rfl⟩) ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ rfl,rfl⟩

private def Loops (text : List Nat) (ws : List Token) :=
  ∀ {s : St}, Bounds s text.length → s.regs R.start = s.regs R.p → 0 ∉ text →
    At s.mem (s.regs R.p) (text ++ [0]) →
    ∃ t, Run B.scan s B.declaration t ∧ Scanned s t text.length ws

private theorem Loops.step (more : Loops cs ts) (ok : Plain w)
    (what : Space c ∧ extra = [] ∨ Mark c ∧ extra = [[c]]) :
    Loops (w ++ c :: cs) (piece w ++ (extra ++ ts)) := by
  intro s h start nz data
  rw [List.length_append,List.length_cons,Nat.add_comm cs.length 1] at h ⊢
  rw [List.append_assoc,List.cons_append,At_append,At_cons] at data
  simp only [List.mem_append,List.mem_cons,not_or] at nz
  have hit : c = 0 ∨ Space c ∨ Mark c := what.elim (fun z => .inr (.inl z.1)) (fun z => .inr (.inr z.1))
  have short := h.take (Nat.le_add_right _ _)
  obtain ⟨t,before,x,ch⟩ := flush short start ok nz.1 hit data.1 data.2.1
  have rest := x.rest h
  have byte : t.mem (t.regs R.p) = c := by
    rw [x.ptr,x.keep _ (.inl (by have := short.high; have := short.table; omega)),data.2.1]
  have one := rest.take (Nat.le_add_right _ _)
  obtain ⟨u,sep,y,next⟩ := separator one ch byte what
  have bytes : At u.mem (u.regs R.p) (cs ++ [0]) := by
    have high := h.high
    have room : s.regs R.p + w.length + 1 + (cs ++ [0]).length ≤ 1200000 := by
      simp only [List.length_append,List.length_cons,List.length_nil]; omega
    rw [y.ptr,x.ptr]
    exact y.input one (x.input short data.2.2 room) room
  obtain ⟨v,after,z⟩ := more (y.rest rest) next nz.2.2 bytes
  exact ⟨v,before.trans (sep.trans after),x.append (y.append z one) short⟩

private theorem loops {text : List Nat} {ws : List Token} (tok : Tokens text ws) : Loops text ws := by
  induction tok with
  | last ok =>
    intro s h start nz data
    obtain ⟨word,last⟩ := At_append.mp data
    obtain ⟨t,path,scanned,ch⟩ := flush h start ok nz (.inl rfl) word (At_cons.mp last).1
    exact ⟨t,path.trans (.yes (decide_eq_true ch) .refl),scanned⟩
  | space ok sp _ ih => exact ih.step (extra := []) ok (.inl ⟨sp,rfl⟩)
  | @mark w c _ _ ok mark _ ih => exact ih.step (extra := [[c]]) ok (.inr ⟨mark,rfl⟩)

/-- The only terminator in the staged input is at `p + text.length`.
No precondition on the bytes beyond it or on the token area is needed. -/
theorem run {text : List Nat} (h : Bounds s text.length) (start : s.regs R.start = s.regs R.p)
    (nz : 0 ∉ text) (data : At s.mem (s.regs R.p) (text ++ [0])) :
    ∃ t, Run B.scan s B.declaration t ∧ Scanned s t text.length (tokenize text) :=
  loops ((tokenize_iff ..).mp rfl) h start nz data

end Scan

private theorem enough {ws out terms} (h : Declaration ws out terms) : 8 ≤ ws.length := by
  have count {xs ts} (tail : Tail xs ts) : 3 ≤ xs.length := by
    induction tail with
    | last => exact Nat.le_refl _
    | plus _ _ ih => simp only [List.length_cons]; omega
  cases h with
  | intro _ _ tail =>
    have := count tail
    simp only [List.length_cons]; omega

/-- The count and both exposed edges are tested by three distinct
branches. Any missed guard rules out *every* source declaration. -/
theorem edges {s : St} {text : List Nat} (size : text.length ≤ 131072)
    (ascii : ∀ c ∈ text, 0 < c ∧ c < 128) (zero : s.mem 524287 = 0)
    (tr : Tracks s.mem (s.regs R.text) text.length (s.regs R.first) (tokenize text))
    (data : At s.mem (s.regs R.text) text) (stop : s.regs R.p = s.regs R.text + text.length)
    (endTok : s.regs R.tok = s.regs R.first + 2*(tokenize text).length) :
    (Rejected B.declaration s ∧ ¬∃ out terms, Equation text out terms) ∨
    (Run B.declaration s B.theoremToken s ∧ 8 ≤ (tokenize text).length ∧ Line text) := by
  have implies {out terms} (eq : Equation text out terms) : 8 ≤ (tokenize text).length := by
    obtain ⟨_,ws,tok,decl⟩ := eq
    rw [(tokenize_iff ..).mpr tok]; exact enough decl
  by_cases short : s.regs R.tok < s.regs R.first + 16
  · refine .inl ⟨⟨s,.yes (decide_eq_true short) .refl,zero⟩,?_⟩
    rintro ⟨_,_,eq⟩
    have := implies eq
    omega
  have len : 8 ≤ (tokenize text).length := by omega
  have pass : Run B.declaration s B.trim s := .no (decide_eq_false short) .refl
  have iff : (s.mem (s.regs R.first) = s.regs R.text ∧
      s.mem (s.regs R.tok-1) = s.regs R.p) ↔ Line text := by
    rw [endTok,stop,tr.trim data (by omega)]
    exact ⟨fun h => ⟨size,h.1,h.2,ascii⟩,fun h => ⟨h.first,h.last⟩⟩
  by_cases front : s.mem (s.regs R.first) = s.regs R.text
  · have miss := decide_eq_false (show ¬s.mem (s.regs R.first) ≠ s.regs R.text from fun h => h front)
    by_cases back : s.mem (s.regs R.tok-1) = s.regs R.p
    · exact .inr ⟨pass.trans (.no miss (.no (decide_eq_false (fun h => h back)) .refl)),len,
        iff.mp ⟨front,back⟩⟩
    · exact .inl ⟨⟨s,pass.trans (.no miss (.yes (decide_eq_true back) .refl)),zero⟩,
        fun ⟨_,_,eq⟩ => back (iff.mpr eq.1).2⟩
  · exact .inl ⟨⟨s,pass.trans (.yes (decide_eq_true front) .refl),zero⟩,
      fun ⟨_,_,eq⟩ => front (iff.mpr eq.1).1⟩

end FormLang.Stage2.AffineParserGuest
