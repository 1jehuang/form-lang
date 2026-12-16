import FormLang.Stage2.LinuxExecRun
import FormLang.Backend.Rv64Execution

/-! Bridges to existing Form execution judgments. `Rv64.Safe` is used only
as a Form-side dynamic side condition for unbounded Nat semantics. Neither
an RV64 machine nor a native execution premise is required. For wrapping
sums there is also a direct bridge from `AffineGuest.Exec`. -/
namespace FormLang.Stage2.LinuxExec
open Artifact (Bytes)
open LinuxSeed
open Isa (Instr MSt Res CodeAt compile)
open Backend

variable {bs : Bytes} {id start : Nat} {code : List Instr} {pc dst : Int} {i : Instr}
  {w : Window} {initial x : State} {s t : MSt} {c : Cost Res}

private theorem safe_effect (pc : Int) (h : Rv64.Safe guestWords i s) :
    allowed s i = true ∧ effect s i = (Isa.stepI i pc s).2.1 := by
  cases i with
  | basic b =>
    cases b with
    | add d a b =>
      have lt : s.regs a + s.regs b < 2^64 := h
      simp only [allowed, effect, AffineGuest.act, AffineGuest.plus, Nat.mod_eq_of_lt lt,
        Isa.stepI, Isa.execB, and_self]
    | ld | st => exact ⟨decide_eq_true h,rfl⟩
    | _ => exact ⟨rfl,rfl⟩
  | _ => exact ⟨rfl,rfl⟩

/-- A safe *Form* trace, even a nonterminating program's finite prefix,
executes at 2..16 x86 instructions per record. `rv` is irrelevant here. -/
theorem Guest.safe {rv} (g : Guest bs id start code)
    (src : Rv64.SRun code guestWords pc s dst t c rv) (rel : Rel w initial s x) :
    ∃ n, Reaches bs w initial (place start pc) x (place start dst) t n ∧
      2*c.get .instr ≤ n ∧ n ≤ 16*c.get .instr := by
  induction src generalizing x with
  | refl => exact ⟨0,⟨_,.refl,rel⟩,by simp,by simp⟩
  | @step p state op p' state' cost _ _ _ _ f step ok _ ih =>
    obtain ⟨allow,eff⟩ := safe_effect p ok
    have first := g.advance f rel allow
    rw [next,eff,step] at first
    obtain ⟨y,run,h⟩ := first
    obtain ⟨n,rest,low,high⟩ := ih h
    have count := Isa.stepI_instr op p state
    rw [step] at count
    have bounds := ticks_bounds (g.fetched f).1 state
    refine ⟨_,rest.pre run,?_⟩
    rw [Cost.add_get, show cost.get .instr = 1 from count]
    omega

/-- The usual ISA judgment, with the existing reachable natural arithmetic
and memory bounds, suffices. It need not be pre-annotated with native PCs. -/
theorem Guest.isa (g : Guest bs id start code) (src : Isa.Steps code pc s dst t c)
    (safe : Rv64.ReachableSafe code guestWords pc s) (rel : Rel w initial s x) :
    ∃ n, Reaches bs w initial (place start pc) x (place start dst) t n ∧
      2*c.get .instr ≤ n ∧ n ≤ 16*c.get .instr := by
  obtain ⟨_,run⟩ := Rv64.SRun.of_fetched
    (Isa.StepsF.of_steps (Isa.fetchW_load s.mem 0 code) src) safe
  exact g.safe run rel

/-- Ordinary source semantics, including inline ASM and arbitrary loops. -/
theorem Guest.source {p} (g : Guest bs id start (compile p)) (src : Isa.Eval p s t c)
    (safe : Rv64.ReachableSafe (compile p) guestWords 0 s) (rel : Rel w initial s x) :
    ∃ n y, Steps bs w.env start x returnIP y (n+1) ∧ Returned w initial t y start ∧
      2*c.get .instr ≤ n ∧ n ≤ 16*c.get .instr := by
  obtain ⟨n,reach,bounds⟩ := g.isa (Isa.compile_run src) safe rel
  obtain ⟨y,run,post⟩ := g.finish reach
  exact ⟨n,y,run,post,bounds⟩

/-! `AffineGuest.Exec` already proves memory bounds but explicitly permits
wrapped additions. Compose paths under `CodeAt`, without assuming a no-wrap
condition or evaluating a candidate with supplied fuel. -/
private def Path (C : List Instr) (p : Int) (s : MSt) (q : Int) (t : MSt) :=
  ∀ ⦃bs id start w initial x⦄, Guest bs id start C → Rel w initial s x →
    ∃ n, Reaches bs w initial (place start p) x (place start q) t n

private theorem Path.trans {p q r s t u} (first : Path code p s q t) (last : Path code q t r u) :
    Path code p s r u := by
  intro bs id start w initial x g rel
  obtain ⟨_,_,steps,h⟩ := first g rel
  obtain ⟨_,rest⟩ := last g h
  exact ⟨_,rest.pre steps⟩

private theorem Path.cast {p q : Int} (h : Path code pc s dst t) (a : pc = p) (b : dst = q) :
    Path code p s q t := by subst p q; exact h

private theorem one (atPC : CodeAt code pc [i]) (ok : allowed s i = true) :
    Path code pc s (next pc s i) (effect s i) := by
  intro bs id start w initial x g rel
  exact ⟨_,g.advance atPC.one rel ok⟩

private theorem basic {b} (atPC : CodeAt code pc [.basic b]) (ok : AffineGuest.ready b s) :
    Path code pc s (pc+1) (AffineGuest.act b s) := by
  apply one (s := s) atPC
  cases b with
  | ld | st => exact decide_eq_true (Nat.lt_trans ok (by decide : AffineGuest.window < guestWords))
  | _ => rfl

private theorem compiled {p} (h : AffineGuest.Exec p s t) :
    ∀ {C pc}, CodeAt C pc (compile p) → Path C pc s (pc + (compile p).length) t := by
  induction h with
  | basic ok => intro C pc loc; exact basic loc ok
  | seq _ _ ih jh =>
    intro C pc loc
    simp only [compile] at loc ⊢
    exact ((ih loc.left).trans (jh loc.right)).cast rfl (by simp; omega)
  | @zero r p q s t hz _ ih =>
    intro C pc loc
    simp only [compile] at loc ⊢
    have branch := one (s := s) loc.left.left.left rfl
    simp only [next, effect, Isa.stepI, hz, ite_true] at branch
    exact (branch.trans ((ih loc.right).cast (by simp; omega) rfl)).cast rfl (by simp; omega)
  | @nonzero r p q s t hn _ ih =>
    intro C pc loc
    simp only [compile] at loc ⊢
    have branch := one (s := s) loc.left.left.left rfl
    have jump := one (s := t) loc.left.right rfl
    simp only [next, effect, Isa.stepI, hn, ite_false] at branch
    simp only [next, effect, Isa.stepI] at jump
    have body := ih loc.left.left.right
    exact ((branch.trans (body.cast (by simp) rfl)).trans
      (jump.cast (by simp; omega) rfl)).cast rfl (by simp; omega)
  | @stop r p s hz =>
    intro C pc loc
    simp only [compile] at loc ⊢
    have branch := one (s := s) loc.left.left rfl
    simp only [next, effect, Isa.stepI, hz, ite_true] at branch
    exact branch.cast rfl (by simp; omega)
  | @more r p s t u hn _ _ ih jh =>
    intro C pc loc
    have loop := jh loc
    simp only [compile] at loc
    have branch := one (s := s) loc.left.left rfl
    have jump := one (s := t) loc.right rfl
    simp only [next, effect, Isa.stepI, hn, ite_false] at branch
    simp only [next, effect, Isa.stepI] at jump
    have body := ih loc.left.right
    refine ((branch.trans (body.cast (by simp) rfl)).trans (jump.cast ?_ ?_)).trans loop
    · simp; omega
    · simp; omega

theorem Guest.wrapping {p} (g : Guest bs id start (compile p)) (src : AffineGuest.Exec p s t)
    (rel : Rel w initial s x) :
    ∃ n y, Steps bs w.env start x returnIP y (n+1) ∧ Returned w initial t y start := by
  obtain ⟨n,path⟩ := compiled src (Isa.codeAt_self _) g rel
  rw [Int.zero_add] at path
  exact ⟨n,g.finish path⟩

end FormLang.Stage2.LinuxExec
