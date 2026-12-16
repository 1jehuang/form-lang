import FormLang.Stage2.LogicFormulaGuestClimb

/-!
# Reset and complete consumption at the bottom of the stack

This is common to the original, nil and cons passes. The actual root test
rules out *all* residual tokens, including deferred lexer errors. Taking
an empty suffix in the backwards syntax invariant now recovers the entire
strict source token list, and hence the statement, without assuming either.
-/
namespace FormLang.Stage2.LogicParserGuest.Climb
open Radix Tactics
open LogicSource (Tokens Formula ident paths admissible_iff)
open LogicLedger (Statement admissible)

structure Start (addr : Names) (d : Pass) (xs : List Raw) (s : St) (f : Table) : Prop where
  ready : Ready addr s f
  binders : Binders addr d.v f
  directive : Directive addr s d.pick
  mode : s.regs R.mode = d.mode
  variableId : s.regs R.variableId = d.v
  tape : Tape s.mem addr 2600000 d.stop xs

structure Rooted (addr : Names) (d : Pass) (xs : List Raw) (s : St) (f : Table)
    (x : Statement) : Prop extends Start addr d xs s f where
  endTok : word s = 0
  found : s.regs R.variableId ≠ 0 → s.mem 5004 ≠ 0
  value : Value addr f d.mode d.v .outer x (s.regs R.node)

variable {addr : Names} {d : Pass} {xs : List Raw} {s t : St} {f g : Table} {x : Statement}

abbrev resetStack (s : St) :=
  store (setReg (setReg (setReg s R.tok 2600000) R.binder 0) R.stack 6000) 6000 0

theorem reset_run (s : St) : Run B.read_formula s B.formula (resetStack s) :=
  .assign (.assign (.assign (.store (.label .refl))))

private theorem reset_frame : Frame s (resetStack s) f f :=
  (Frame.same (s := s) (t := setReg (setReg (setReg s R.tok 2600000) R.binder 0) R.stack 6000)
    rfl rfl rfl rfl).trans (.write 6000 0 (by decide))

private theorem Start.input (m : Start addr d xs s f) : Input addr d .outer xs (resetStack s) f := by
  refine ⟨?_,m.binders,(reset_frame (f := f)).directive m.directive,m.mode,m.variableId,rfl,
    m.tape.frame (reset_frame (f := f)).tokens⟩
  exact m.ready.frame rfl rfl rfl rfl fun i ne => ite_eq_right
    (show i ≠ 6000 from fun eq => ne (eq.symm ▸ (by unfold Local; decide : Local 6000)))

private theorem absent (pending : Pending s) : Rejected B.absent s :=
  ⟨store s 524286 9,.store (.label .refl),by change 9 ≠ 0; decide,pending.2⟩

theorem root_guards (pending : Pending s) (ok : ¬Rejected B.root s) :
    word s = 0 ∧ (s.regs R.variableId ≠ 0 → s.mem 5004 ≠ 0) := by
  by_cases endTok : word s = 0
  · exact ⟨endTok,fun someVar notFound => ok ((absent pending).before
      (.no (decide_eq_false (fun ne => ne endTok)) (.no (decide_eq_false someVar)
        (.yes (decide_eq_true notFound) .refl))))⟩
  exact False.elim (ok (.stop pending (.yes (decide_eq_true endTok) .refl)))

/-- Kernel-checked `read_formula` to `root` for an arbitrary pass. All
callee runs were matched inside this derivation; the only external
operation in the context is the radix primitive's physical contract. -/
theorem one_pass (C : Context addr) (m : Start addr d xs s f) (ok : ¬Rejected B.read_formula s) :
    ∃ t g ts x, Run B.read_formula s B.root t ∧ Frame s t f g ∧ xs = ts.map Raw.good ∧
      Formula 129 .outer .loose ts x [] ∧ Guard d s t (paths x) ∧ Rooted addr d xs t g x := by
  have pre := reset_run s
  have l : Level 129 (resetStack s) := ⟨by change 6000 ≤ 6000; decide,rfl⟩
  obtain ⟨t,g,x,ys,inner,post,_⟩ := formula C 129 m.input l (noReject ok pre)
  have bottom : top t = 0 := post.toStay.top_eq l
  have run := (pre.trans inner).trans (root_run bottom)
  obtain ⟨endTok,found⟩ := root_guards (s := tagged t) post.out.pending (noReject ok run)
  have endTape := post.out.tape.ended endTok
  obtain ⟨ts,strict,parsed⟩ := post.parse [] endTape
  have fr : Frame s (tagged t) f g :=
    (reset_frame.trans post.toFrame).trans (.same rfl rfl rfl rfl)
  have final : Ready addr (tagged t) g := post.out.ready.set _ _ (by decide)
  refine ⟨_,g,ts,x,run,fr,strict,parsed,?_,⟨final,post.out.binders,fr.directive m.directive,
    fr.mode.trans m.mode,fr.variableId.trans m.variableId,m.tape.frame fr.tokens⟩,
    endTok,found,post.value⟩
  exact Guard.move post.guard rfl rfl

/-- Presence is checked at `root`. Legality of all tails comes from the
individual ledger scanners, including those beneath binders. -/
theorem Rooted.allowed (r : Rooted addr d xs t g x) (zero : s.mem 5004 = 0)
    (guard : Guard d s t (paths x)) :
    ∀ k, d.pick.map ident = some k → admissible k x = true := by
  intro k eq
  obtain ⟨w,pick,rfl⟩ := Option.map_eq_some_iff.mp eq
  have sel := r.directive
  rw [pick] at sel
  have nz : t.regs R.variableId ≠ 0 := fun e => sel.1 (sel.2.symm.trans e)
  obtain ⟨tails,seen⟩ := guard w pick
  exact admissible_iff.mpr ⟨(seen.mp (r.found nz)).resolve_left (fun ne => ne zero),tails⟩

end FormLang.Stage2.LogicParserGuest.Climb
