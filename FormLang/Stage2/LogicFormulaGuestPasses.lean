import FormLang.Stage2.LogicFormulaGuestReplay

/-!
# Joining the three physical passes

The implication uses the original root at 5005 and the cons root in
`node`. Only *after* interning it, the final conjunction loads the nil
root from 5006. Both saves are proved live in this same evolving table.
-/
namespace FormLang.Stage2.LogicParserGuest.Climb
open Radix Tactics
open LogicSource (Tokens Bytes Formula ident)
open LogicLedger (Statement admissible)

structure Result (addr : Names) (s : St) (f : Table) (x : Statement) (ind : Option Nat) : Prop where
  ready : Ready addr s f
  binders : Binders addr (s.regs R.variableId) f
  root : RootValue addr f x ind (s.regs R.node)

variable {addr : Names} {xs : List Raw} {ts : Tokens} {s : St} {f : Table}
  {x : Statement} {stop : Nat} {w : Bytes} {pick : Option Bytes}

private abbrev stepReq (s : St) := request (setReg s R.tag 1) (s.mem 5005) (s.regs R.node) 6
private abbrev goalReq (s : St) := request (setReg s R.tag 2) (s.mem 5006) (s.regs R.node) 7

private theorem successor_run (r : Rooted addr ⟨stop,some w,2,addr w⟩ xs s f x) :
    Run B.root s B.intern (stepReq s) := by
  have nz : s.regs R.variableId ≠ 0 := fun eq => r.directive.1 (r.variableId.symm.trans eq)
  exact .no (decide_eq_false (fun ne => ne r.endTok)) (.no (decide_eq_false nz)
    (.no (decide_eq_false (r.found nz)) (.yes (decide_eq_true r.mode)
      (.assign (.assign (.assign (.assign (.jump .refl))))))))

private theorem step_run (s : St) : Run B.step_done s B.intern (goalReq s) :=
  .assign (.assign (.assign (.assign (.jump .refl))))

private theorem successor (C : Context addr) (r : Rooted addr ⟨stop,some w,2,addr w⟩ xs s f x)
    (orig : Value addr f 0 (addr w) .outer x (s.mem 5005))
    (nil : Value addr f 1 (addr w) .outer x (s.mem 5006)) (ok : ¬Rejected B.root s) :
    ∃ u h, Run B.root s B.parsed u ∧ Across s u f h ∧ Result addr u h x (some (ident w)) := by
  have pre := successor_run r
  have step : Ready addr (stepReq s) f := r.ready.frame rfl rfl rfl rfl fun _ _ => rfl
  have one : Frame s (stepReq s) f f := .same rfl rfl rfl rfl
  obtain ⟨t,g,first,m,ret⟩ := C.call step (r := 6) (orig.root step.inv) (by change 1 ≤ 5; decide)
    (r.value.bound step.inv) rfl (noReject ok pre)
  have imp : Hit g 1 (s.mem 5005) (s.regs R.node) (t.regs R.node) := returned_hit ret
  have st := one.trans (returned_frame step ret)
  have saved : Value addr g 1 (addr w) .outer x (t.mem 5006) := by
    rw [st.nil]; exact nil.grow st.grow
  have run := (pre.trans first).trans (step_run t)
  have goal : Ready addr (goalReq t) g := m.frame rfl rfl rfl rfl fun _ _ => rfl
  have two : Frame t (goalReq t) g g := .same rfl rfl rfl rfl
  obtain ⟨u,h,second,final,last⟩ := C.call goal (r := 7) (saved.root goal.inv)
    (by change 2 ≤ 5; decide) (imp.bound goal.inv) rfl (noReject ok run)
  have tu := two.trans (returned_frame goal last)
  have all := st.trans tu
  have bs := r.binders.other ret (by change 1 ≤ 5; decide) (by change 1 ≠ 3; decide)
  refine ⟨u,h,run.trans second,all.across,final,?_,.induction r.directive.1 (orig.grow all.grow)
    (saved.grow tu.grow) (r.value.grow all.grow) (imp.grow tu.grow) (returned_hit last)⟩
  rw [all.variableId,r.variableId]
  exact bs.other last (by change 2 ≤ 5; decide) (by change 2 ≠ 3; decide)

private theorem induction_run (C : Context addr) (r : Rooted addr ⟨stop,some w,0,addr w⟩ xs s f x)
    (strict : xs = ts.map Raw.good) (parsed : Formula 129 .outer .loose ts x [])
    (ok : ¬Rejected B.root s) :
    ∃ u h, Run B.root s B.parsed u ∧ Across s u f h ∧ Result addr u h x (some (ident w)) := by
  have nz : addr w ≠ 0 := r.directive.1
  obtain ⟨t,g,nilRun,st,nil,original,_⟩ := r.replay C strict parsed nz (by change 0 < 2; decide) ok
  obtain ⟨u,h,consRun,tu,cons,saved,keep⟩ := nil.replay C strict parsed nz (by change 1 < 2; decide)
    (noReject ok nilRun)
  have run := nilRun.trans consRun
  have orig : Value addr h 0 (addr w) .outer x (u.mem 5005) := by
    rw [keep rfl,show t.mem 5005 = s.regs R.node from original]
    exact r.value.grow (st.trans tu).grow
  have base : Value addr h 1 (addr w) .outer x (u.mem 5006) := by
    rw [show u.mem 5006 = t.regs R.node from saved]
    exact nil.value.grow tu.grow
  obtain ⟨v,j,done,uv,result⟩ := successor C cons orig base (noReject ok run)
  exact ⟨v,j,run.trans done,(st.trans tu).trans uv,result⟩

private theorem finish (C : Context addr) {v : Nat} (r : Rooted addr ⟨stop,pick,0,v⟩ xs s f x)
    (strict : xs = ts.map Raw.good) (parsed : Formula 129 .outer .loose ts x [])
    (ok : ¬Rejected B.root s) :
    ∃ t g, Run B.root s B.parsed t ∧ Across s t f g ∧ Result addr t g x (pick.map ident) := by
  cases pick with
  | none =>
    have zero : s.regs R.variableId = 0 := r.directive
    have z : v = 0 := r.variableId.symm.trans zero
    subst v
    have run : Run B.root s B.parsed s := .no (decide_eq_false (fun ne => ne r.endTok))
      (.yes (decide_eq_true zero) .refl)
    exact ⟨s,f,run,Frame.refl.across,r.ready,by rw [zero]; exact r.binders,.direct r.value⟩
  | some w =>
    have eq : v = addr w := r.variableId.symm.trans r.directive.2
    subst v
    exact induction_run C r strict parsed ok

/-- On a live continuation the *actual path* from the first reset reaches
`parsed`, consuming the complete raw stream and recovering both a syntax
witness and the original row graph. No claim, tokenization, or ledger
admissibility test is supplied by the caller. -/
theorem read_formula (C : Context addr) (ready : Ready addr s (fun _ _ => 0))
    (sel : Directive addr s pick) (mode : s.regs R.mode = 0) (zero : s.mem 5004 = 0)
    (tape : Tape s.mem addr 2600000 stop xs) (ok : ¬Rejected B.read_formula s) :
    ∃ t g ts x, Run B.read_formula s B.parsed t ∧ xs = ts.map Raw.good ∧
      Formula 129 .outer .loose ts x [] ∧ (∀ k, pick.map ident = some k → admissible k x = true) ∧
      Across s t (fun _ _ => 0) g ∧ Result addr t g x (pick.map ident) := by
  have initial : Start addr ⟨stop,pick,0,s.regs R.variableId⟩ xs s (fun _ _ => 0) :=
    ⟨ready,.empty,sel,mode,rfl,tape⟩
  obtain ⟨t,g,ts,x,run,st,strict,parsed,guard,root⟩ := one_pass C initial ok
  obtain ⟨u,h,done,tu,result⟩ := finish C root strict parsed (noReject ok run)
  exact ⟨u,h,ts,x,run.trans done,strict,parsed,root.allowed zero guard,st.across.trans tu,result⟩

end FormLang.Stage2.LogicParserGuest.Climb
