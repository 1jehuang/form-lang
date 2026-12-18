import FormLang.Experiments.XpsPage
import FormLang.Backend.X64StackLow

/-! The high direct-map stack of Invoke.wrapper is not an EFI stack.
Specialize the existing low identity-translation model instead. Only the
six save slots need read/write hits. No TLB or platform behavior is inferred
from merely observing a CPUID value. -/
namespace FormLang.Experiments.XpsPage
open Isa Backend.X64
open Backend.X64.Dispatch.Low (Stable Hit)

private def core : List XInstr :=
  match lowerA code [] with
  | .ok p => p
  | .error _ => []

private theorem core_ok : lowerA code [] = .ok core := rfl
private theorem layout : program = pro 0 ++ (core ++ (Invoke.suffix ++ [.ret])) := rfl
private theorem coreSize : start code code.length = core.length := rfl

private def registersOnly : XInstr → Bool
  | .movI .. | .lea .. | .movR .. | .zero .. | .subR .. | .cmovb ..
  | .test .. | .jz .. | .jmp .. => true
  | _ => false

private theorem stableStep (i : XInstr) (h : registersOnly i) (t : XSt) :
    Stable t (exec1 i t) := by
  cases i <;> try contradiction
  all_goals first | exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | (rw [exec1]; split <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩)

-- This proof also rules out execution of the suffix before the core ends.
private theorem frameRun {s t : XSt} {a b : Int} {n : Nat} (h : XSteps core a s b t n)
    (post : List XInstr) : XSteps (core ++ post) a s b t n ∧ Stable s t := by
  have checked : ∀ i ∈ core, registersOnly i := by decide
  induction h with
  | refl => exact ⟨.refl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | @step pc t i _ _ _ _ hf hn _ ih =>
    unfold fetchX at hf
    split at hf
    · rename_i hp
      obtain ⟨lt, eq⟩ := List.getElem?_eq_some_iff.mp hf
      refine ⟨.step ?_ hn ih.1, (stableStep i (checked i ?_) t).trans ih.2⟩
      · rw [fetchX, ite_eq_left hp, List.getElem?_append_left lt]; exact hf
      · exact eq ▸ List.getElem_mem lt
    · contradiction

/-- SysV entry after CALL. Only actual homed machine words are needed.
No assumptions about a corresponding ISA memory or its contents. -/
structure Frame (t : XSt) : Prop where
  room : 48 ≤ t.r RSP
  aligned : t.r RSP % 16 = 8
  savedSlots : ∀ i, i < 6 → ∀ w, Hit t.m (t.r RSP - 8*(i+1)) w
  returnSlot : Hit t.m (t.r RSP) false
  words : ∀ q, q < 16 → t.r q < W
  supervisor : t.m.cpl ≠ 3
  direction : t.df = false

def arguments (t : XSt) : Row := ⟨t.r 7, t.r 6, t.r 2, t.r 1⟩

private def inputs (t : XSt) : MSt :=
  ⟨fun r => t.r ((homeO r).getD 0), fun _ => 0⟩

-- The register-only body is run with *all* memory protected. Thus no ISA
-- access can be assumed safe by mapping it to the wrong address space.
private def strict (t : XSt) : Env := ⟨0, t.r RSP, fun _ => True, t.m.mem⟩

private theorem startRel {t : XSt} (h : Frame t) :
    Rel (strict (execL (pro 0) t)) (inputs t) (execL (pro 0) t) := by
  obtain ⟨regs, _, _, ctx⟩ := Dispatch.Low.pushes saved t (by decide) h.room
    (fun k hk => h.savedSlots k hk true)
  have prologue : execL (pro 0) t = (execL (saved.map .push) t).set GP 0 := by
    rw [pro, execL_append]; rfl
  rw [prologue]
  generalize execL (saved.map .push) t = a at regs ctx ⊢
  refine ⟨?_, rfl, ?_, ?_, ?_, ?_, fun _ _ => rfl, ?_⟩
  · simp [strict]
  · intro r q hq
    obtain ⟨_, sp, _, _, gp⟩ := homeO_ne hq
    rw [set_r, ite_eq_right gp, regs, ite_eq_right sp]
    simp [inputs, hq]
  · intro r q hq
    simpa [inputs, hq] using h.words q (homeO_ne hq).1
  · exact fun _ hx => False.elim (hx.2.2 trivial)
  · exact fun _ hx => False.elim (hx.2.2 trivial)
  · exact fun he => h.supervisor (ctx.cpl.symm.trans he)

private def withResults (v : XSt) := execL Invoke.results v

private theorem unchanged {a v : XSt} {u : MSt} (rel : Rel (strict a) u v) :
    (withResults v).m.mem = a.m.mem ∧ (withResults v).r RSP = a.r RSP :=
  ⟨funext fun k => rel.frame k trivial, rel.rsp⟩

private theorem initialized {t : XSt} (h : Frame t) :
    let a := execL (pro 0) t
    a.m.mem = (execL (saved.map .push) t).m.mem ∧ a.r RSP = t.r RSP - 48 ∧ Stable t a := by
  obtain ⟨regs, _, _, ctx⟩ := Dispatch.Low.pushes saved t (by decide) h.room
    (fun k hk => h.savedSlots k hk true)
  have eq : execL (pro 0) t = (execL (saved.map .push) t).set GP 0 := by
    rw [pro, execL_append]; rfl
  rw [eq]
  generalize execL (saved.map .push) t = a at regs ctx ⊢
  exact ⟨rfl, (set_r a GP 0 RSP).trans (regs RSP),
    ⟨ctx.tlb, ctx.cr3, ctx.cpl, ctx.smap, ctx.ac, ctx.pkru⟩⟩

private theorem runCore {t : XSt} (h : Frame t) (hrow : (arguments t).valid) :
    ∃ v n, XSteps program 0 t (7 + (core.length : Int)) v n ∧
      Span.mk ((withResults v).r 0) ((withResults v).r 2) = choose (arguments t) ∧
      (withResults v).m.mem = (execL (saved.map .push) t).m.mem ∧
      (withResults v).r RSP = t.r RSP - 48 ∧ Stable t (withResults v) := by
  let a := execL (pro 0) t
  obtain ⟨u, _, e, _, res⟩ := guarded (strict a) (inputs t) hrow
  obtain ⟨n, sr⟩ := gsrun e (codeAt_self code)
  rw [Int.zero_add] at sr
  obtain ⟨v, run, rel, _⟩ := sim core_ok sr a (by omega) (by omega) (startRel h)
  rw [Int.toNat_natCast, ← show code = compile source by rfl, coreSize, show start code (0:Int).toNat = 0 by rfl] at run
  obtain ⟨path, st⟩ := frameRun run (Invoke.suffix ++ [.ret])
  have r0 : XSteps program 0 t 7 a 7 := by
    rw [layout]
    exact run_seq _ (core ++ (Invoke.suffix ++ [.ret])) (pro 0) [] t (by simp) (by decide)
  have r1 : XSteps program 7 a (7 + (core.length : Int)) v n := by
    rw [layout]; exact path.shift (pro 0)
  obtain ⟨mem, sp, ps⟩ := initialized h
  obtain ⟨keep, rsp⟩ := unchanged rel
  have resultCtx : Stable v (withResults v) := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  refine ⟨v, _, r0.trans r1, ?_, keep.trans mem, rsp.trans sp, (ps.trans st).trans resultCtx⟩
  change Span.mk (v.r 8) (v.r 9) = _
  rw [rel.reg 4 8 rfl, rel.reg 5 9 rfl]; exact res

private theorem finish {t v : XSt} (h : Frame t)
    (mem : v.m.mem = (execL (saved.map .push) t).m.mem)
    (sp : v.r RSP = t.r RSP - 48) (stable : Stable t v) :
    let u := execL epi v
    (∀ r ∈ saved, u.r r = t.r r) ∧ u.r RSP = t.r RSP ∧
    u.r 0 = v.r 0 ∧ u.r 2 = v.r 2 ∧
    (∀ p, p < t.r RSP - 48 ∨ t.r RSP ≤ p → u.m.mem p = t.m.mem p) ∧ Stable t u := by
  have room := h.room
  have hs : saved.length = 6 := rfl
  have slot (k : Nat) (hk : k < 6) : v.r RSP + 8*k = t.r RSP - 8*(6-1-k+1) := by omega
  have push := Dispatch.Low.pushes saved t (by decide) h.room (fun k hk => h.savedSlots k hk true)
  obtain ⟨a,b,c,d,e⟩ := Dispatch.Low.pops saved.reverse v (by decide) (by decide) (by
    intro k hk
    rw [List.length_reverse, hs] at hk
    rw [slot k hk]
    exact stable.hit (h.savedSlots _ (by omega) false))
  intro u
  refine ⟨?_, ?_, c 0 (by decide) (by decide), c 2 (by decide) (by decide), ?_, stable.trans e⟩
  · intro r hr
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem (List.mem_reverse.mpr hr)
    have lt : k < 6 := by simpa [hs] using hk
    have eq := b k hk
    rw [mem, slot k lt, push.2.1 _ (by omega), List.getElem_reverse] at eq
    rw [List.getElem_reverse]
    exact eq
  · rw [List.length_reverse, hs] at a
    change u.r RSP = v.r RSP + 8*6 at a
    omega
  · intro p hp
    change (execL (saved.reverse.map .pop) v).m.mem p = _
    rw [d, mem]; exact push.2.2.1 p hp

/-- Low identity-stack execution all the way to the actual RET with only
six save slots changed, an intact readable return target and both results. -/
theorem identityStack {t : XSt} (h : Frame t) (hrow : (arguments t).valid) :
    ∃ u pc n, XSteps program 0 t pc u n ∧ fetchX program pc = some .ret ∧
      Span.mk (u.r 0) (u.r 2) = choose (arguments t) ∧
      (∀ r ∈ saved, u.r r = t.r r) ∧ u.r RSP = t.r RSP ∧ u.df = false ∧
      Hit u.m (u.r RSP) false ∧ u.m.mem (u.r RSP) = t.m.mem (t.r RSP) ∧
      Stable t u ∧ (∀ p, p < t.r RSP - 48 ∨ t.r RSP ≤ p → u.m.mem p = t.m.mem p) := by
  obtain ⟨v, n, path, res, mem, sp, stable⟩ := runCore h hrow
  obtain ⟨savedRegs, restored, rax, rdx, keep, st⟩ := finish h mem sp stable
  have ep := run_seq program [.ret] Invoke.suffix (pro 0 ++ core) v
    (by rw [layout]; simp) (by decide)
  rw [List.length_append, Int.natCast_add, show (pro 0).length = 7 by rfl] at ep
  have run := path.trans ep
  have final : execL Invoke.suffix v = execL epi (withResults v) := execL_append Invoke.results epi v
  rw [final] at run
  refine ⟨_, _, _, run, ?_, ?_, savedRegs, restored, run.df.trans h.direction, ?_, ?_, st, keep⟩
  · rfl
  · rw [rax, rdx]; exact res
  · rw [restored]; exact st.hit h.returnSlot
  · rw [restored]; exact keep _ (Or.inr (Nat.le_refl _))

end FormLang.Experiments.XpsPage
