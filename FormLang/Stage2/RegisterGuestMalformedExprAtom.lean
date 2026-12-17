import FormLang.Stage2.RegisterGuestExprBadAtom
import FormLang.Stage2.RegisterGuestExprRefuse

/-!
# Reading an arbitrary atom at the running assembler's cursor

A successful alternative records only spelling. To continue through `[` we
actually push a frame. If the inner expression stops on anything but `]`,
we run its reduction, or its guard refusal, before following the bad close.
An operator on the outer frame may already be pending.
-/
namespace FormLang.Stage2.RegisterGuest.ExprExec.Malformed
open NamedScalar
open NamedControl (Marked MarkedRow erase)
open NamedParse (Names expression)

def Halt (s : St) : Prop :=
  ∃ t, Run B.atom s B.halt t ∧ t.mem 524285 = s.mem 524285 ∧ t.mem 524287 = s.mem 524287

def Prefix (ns : Names) (s : St) (ts : MarkedRow) : Prop :=
  ∃ (xs ys : MarkedRow) (e : Expr ns.length true), ts = xs ++ ys ∧ erase xs = expression ns e ∧
    s.mem (s.regs R.p + 3*xs.length) ≠ 43 ∧ s.mem (s.regs R.p + 3*xs.length) ≠ 45

def Progress (d : Dict) (ns vs : Names) (ts : MarkedRow) : Prop :=
  ∀ {s : St} {base depth : Nat}, Env d ns vs s → Context s true base depth →
    Tape d s.mem (s.regs R.p) (ts ++ [lf]) → Prefix ns s ts ∨ Halt s

def Atom (d : Dict) (ns vs : Names) (ts : MarkedRow) : Prop :=
  ∀ {s : St} {b : Bool} {base depth : Nat}, Env d ns vs s → Context s b base depth →
    Tape d s.mem (s.regs R.p) (ts ++ [lf]) →
    (∃ (xs ys : MarkedRow) (e : Expr ns.length b), ts = xs ++ ys ∧ erase xs = expression ns e) ∨ Halt s

variable {d : Dict} {ns vs : Names} {ts xs : MarkedRow} {s t : St} {g : Bool}
  {m : Nat → Nat} {base depth p c a n : Nat} {bs : List Isa.Basic}

/-- A guarded reduction may refuse with the original pointer already out
of bounds. In that case its emitted interval is empty. -/
theorem kept (out : Delta s t a n bs) (cap : t.regs R.pc < 75672 ∨ t.regs R.pc = s.regs R.pc)
    (i : Nat) (lo : 75672 ≤ i) : t.mem i = s.mem i :=
  out.same i (.inr (by omega)) (by omega)

theorem Halt.before (h : Halt t) (run : Run B.atom s B.atom t) (out : Delta s t a n bs)
    (cap : t.regs R.pc < 75672) : Halt s := by
  obtain ⟨u,path,split,total⟩ := h
  exact ⟨_,run.trans path,split.trans (kept out (.inl cap) _ (by decide)),
    total.trans (kept out (.inl cap) _ (by decide))⟩

theorem tail_tape (out : Delta s t a n bs) (lo : 1500000 ≤ s.regs R.p)
    (cap : t.regs R.pc < 75672) (tape : Tape d s.mem (s.regs R.p + 3*n) ts) :
    Tape d t.mem (t.regs R.p) ts := by
  rw [out.p]
  exact tape.frame fun i low _ => out.high cap _ (by omega)

/-- Invert an ASCII lookahead, including the case of the LF sentinel.
Names cannot alias punctuation, even for an unbound dictionary entry. -/
theorem punctuation (sym : Symbols d ns vs m) (tape : Tape d m p (ts ++ [lf]))
    (hit : m p = c) (low : 32 < c) (high : c ≤ 127) :
    ∃ gap rest, ts = (.sym c,gap) :: rest := by
  cases ts with
  | nil =>
    have line : m p = 10 := tape.1.code
    omega
  | cons tok ts =>
    obtain ⟨tok,gap⟩ := tok
    rw [tape.1.code] at hit
    cases tok with
    | name x =>
      have := (sym.bounds x tape.1.ok).1
      change d x = c at hit
      omega
    | lit => change 1 = c at hit; omega
    | sym k => change k = c at hit; subst k; exact ⟨gap,ts,rfl⟩
    | eol => change 10 = c at hit; omega

theorem guards {e : Expr ns.length true} (env : Env d ns vs s) (ctx : Context s true base depth)
    (text : Text d s.mem (s.regs R.p) (expression ns e)) :
    (s.regs R.pc + 4*exprLast e < 75536 ∧ (e.expand base base depth).ok = true) ∨ Halt s := by
  by_cases good : s.regs R.pc + 4*exprLast e < 75536 ∧ (e.expand base base depth).ok = true
  · exact .inl good
  obtain ⟨_,_,_,run,_,_,out,cap⟩ := reject ns e env ctx text good
  exact .inr ⟨_,run,kept out cap _ (by decide),kept out cap _ (by decide)⟩

private theorem bad_close (zero : s.regs R.op = 0) (inner : s.regs R.sp ≠ 5200)
    (stop : s.mem (s.regs R.p) ≠ 43 ∧ s.mem (s.regs R.p) ≠ 45)
    (miss : s.mem (s.regs R.p) ≠ 93) : Run B.combine s B.halt (minus s) := by
  refine Run.yes (l := .first) (decide_eq_true zero) ?_
  refine Run.assign (Run.assign (Run.no (decide_eq_false stop.1) ?_))
  refine Run.assign (Run.no (decide_eq_false stop.2) (Run.no (decide_eq_false inner) ?_))
  exact Run.yes (l := .halt) (decide_eq_true miss) Run.refl

private theorem check_close {e : Expr ns.length true} (env : Env d ns vs s)
    (ctx : Context s true base depth) (inner : s.regs R.sp ≠ 5200)
    (tape : Tape d s.mem (s.regs R.p) xs) (spell : erase xs = expression ns e)
    (stop : s.mem (s.regs R.p + 3*xs.length) ≠ 43 ∧ s.mem (s.regs R.p + 3*xs.length) ≠ 45) :
    s.mem (s.regs R.p + 3*xs.length) = 93 ∨ Halt s := by
  by_cases hit : s.mem (s.regs R.p + 3*xs.length) = 93
  · exact .inl hit
  right
  have text := Text.ofTape tape
  rw [spell] at text
  obtain ⟨room,ok⟩ | fault := guards env ctx text
  · obtain ⟨t,run,out⟩ := reduce ns e env ctx text room (.internal (.inl inner)) ok
    rw [internalEnd] at run
    have cap : t.regs R.pc < 75672 := out.pc ▸ expr_end_bound room ok
    have look := out.look env.lo cap
    rw [length_eq spell] at look
    have edge := bad_close (s := t) (out.op.trans (ctx.first rfl).1) (by rwa [out.sp])
      (by rwa [look]) (by rwa [look])
    exact ⟨_,run.trans edge,kept out.toDelta (.inl cap) _ (by decide),
      kept out.toDelta (.inl cap) _ (by decide)⟩
  · exact fault

private theorem classify_load (sub : Progress d ns vs ts) :
    Atom d ns vs ((.sym 91,g) :: ts) := by
  intro s b base depth env ctx tape
  by_cases room : s.regs R.pc < 75536
  · by_cases stack : depth < 16
    · obtain ⟨t,path,push,env',ctx',_⟩ := load_push env ctx (xs := erase (ts ++ [lf]))
        (Text.ofTape tape) room stack
      have cap : t.regs R.pc < 75672 := by rw [push.pc]; exact Nat.lt_trans room (by decide)
      have tail : Tape d t.mem (t.regs R.p) (ts ++ [lf]) :=
        tail_tape push.toDelta env.lo cap tape.2
      obtain ⟨xs,ys,e,rfl,spell,stop⟩ | fault := sub env' ctx' tail
      · rw [List.append_assoc] at tail
        obtain ⟨input,rest⟩ := Tape.append_iff.mp tail
        have inner : t.regs R.sp ≠ 5200 := by rw [ctx'.sp]; omega
        obtain close | fault := check_close env' ctx' inner input spell stop
        · obtain ⟨gap,us,rfl⟩ := punctuation env'.sym rest close (by decide) (by decide)
          refine .inl ⟨(.sym 91,g) :: (xs ++ [(.sym 93,gap)]),us,.load e,?_,?_⟩
          · simp only [List.cons_append,List.append_assoc,List.nil_append]
          · rw [expression,← spell]; simp [erase]
        · exact .inr (fault.before path push.toDelta cap)
      · exact .inr (fault.before path push.toDelta cap)
    · have full : 5248 ≤ s.regs R.sp := by rw [ctx.sp]; omega
      have edge := atom_open room tape.1.code
      exact .inr ⟨_,edge.trans (Run.yes (l := .halt) (decide_eq_true full) Run.refl),rfl,rfl⟩
  · exact .inr ⟨_,Run.yes (l := .halt) (decide_eq_true (Nat.le_of_not_lt room)) Run.refl,rfl,rfl⟩

private theorem bad_start {tok : Marked} (sym : Symbols d ns vs s.mem)
    (cell : Cell d s.mem (s.regs R.p) tok) (bad : ¬AtomStart ns tok.1) : Halt s := by
  obtain ⟨_,run,same⟩ := atom_bad_start sym cell bad
  exact ⟨_,run,congrFun same _,congrFun same _⟩

/-- Both the first operand and the nonbinary right operand can open a load.
The only recursive call here starts strictly after that opening token. -/
theorem classify_atom (sub : ∀ us : MarkedRow, us.length < ts.length → Progress d ns vs us) :
    Atom d ns vs ts := by
  intro s b base depth env ctx tape
  cases ts with
  | nil => exact .inr (bad_start env.sym tape.1 (fun h => h))
  | cons tok ts =>
    obtain ⟨tok,gap⟩ := tok
    cases tok with
    | name x =>
      by_cases here : x ∈ ns
      · obtain ⟨i,rfl⟩ := List.mem_iff_get.mp here
        exact .inl ⟨[(.name (ns.get i),gap)],ts,.reg i,rfl,rfl⟩
      · exact .inr (bad_start env.sym tape.1 here)
    | lit v => exact .inl ⟨[(.lit v,gap)],ts,.lit ⟨v,tape.1.ok⟩,rfl,rfl⟩
    | sym c =>
      by_cases start : c = 91
      · subst c
        exact classify_load (sub ts (Nat.lt_succ_self _)) env ctx tape
      · exact .inr (bad_start env.sym tape.1 start)
    | eol => exact .inr (bad_start env.sym tape.1 (fun h => h))

end FormLang.Stage2.RegisterGuest.ExprExec.Malformed
