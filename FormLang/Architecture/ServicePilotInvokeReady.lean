import FormLang.Architecture.BootCacheData
import FormLang.Backend.X64GuestWrapperLow

/-! Readiness along the sequential `form_invoke` path, including the actual
translation and PSC effects of `exec1`. Only the six entry pushes write data.
Once past them, no branch can return to the prologue, so the body needs no
stack bound or hypothesis about the addresses loaded by the guest. -/
namespace FormLang.Architecture.ServicePilotInvokeReady
open Backend.X64 BootCacheWalk Sys.KBootPages

private def safeAt (p : Int) : XInstr → Bool
  | .push _ => decide (p < 6)
  | .st .. | .stn .. | .ldz .. => false
  | .jz o | .jmp o => decide (6 ≤ p ∧ 7 ≤ p + o)
  | _ => decide (6 ≤ p)

private theorem layout : Invoke.program.zipIdx.all (fun z => safeAt z.2 z.1) := by
  decide +kernel

private theorem site {p i} (f : fetchX Invoke.program p = some i) : safeAt p i := by
  unfold fetchX at f
  split at f <;> try contradiction
  rename_i hp
  have m : (i, p.toNat) ∈ Invoke.program.zipIdx :=
    List.mem_of_getElem? (i := p.toNat) (by simp [List.getElem?_zipIdx, f])
  simpa only [Int.toNat_of_nonneg hp] using List.all_eq_true.mp layout _ m

variable {b : ByteArray} {t : Tenant}

private theorem setReg {s : X86.MSt} (h : Ready b t s) (r v : Nat) :
    Ready b t { s with reg := X86.upd s.reg r v } :=
  ⟨⟨h.live.certified, h.live.tables, h.live.activeRoot⟩, h.psc,
    ⟨h.tlb.globals, h.tlb.localFrame⟩, h.user⟩

private theorem push {x : XSt} (h : Ready b t x.m) (sp : x.r RSP < X86.KBASE) (r : Nat) :
    Ready b t (exec1 (.push r) x).m ∧ (exec1 (.push r) x).r RSP < X86.KBASE := by
  let y := x.set RSP (x.r RSP - 8)
  have low : y.m.reg RSP < X86.KBASE := by
    change y.r RSP < X86.KBASE
    simp only [y, set_r, ite_true]
    omega
  have hy : Ready b t y.m := setReg h RSP _
  refine ⟨BootCacheData.Ready.store hy RSP r low, ?_⟩
  change (X86.step (.st RSP r) y.m).1.reg RSP < X86.KBASE
  simp only [X86.step]
  split <;> exact low

private theorem step {p q : Int} {i : XInstr} {x : XSt}
    (h : Ready b t x.m) (sp : p < 6 → x.r RSP < X86.KBASE)
    (ok : safeAt p i) (a : next i p x = some q) :
    Ready b t (exec1 i x).m ∧ (q < 6 → (exec1 i x).r RSP < X86.KBASE) := by
  cases i <;> simp only [safeAt, decide_eq_true_eq, Bool.false_eq_true] at ok <;> try contradiction
  case push r =>
    have hp := push h (sp ok) r
    exact ⟨hp.1, fun _ => hp.2⟩
  all_goals
    have past : 6 ≤ q := by
      simp only [next, Option.some.injEq] at a
      first | omega | split at a <;> omega
    refine ⟨?_, fun hq => False.elim (Int.not_lt.mpr past hq)⟩
  case ld rd ra => exact h.load rd ra
  case pop r => exact setReg (h.load r RSP) RSP _
  case cmovb => simp only [exec1]; split <;> first | exact h | apply setReg h
  all_goals first | exact h | apply setReg h

private theorem along {p q : Int} {x z : XSt} {n : Nat}
    (h : Ready b t x.m) (sp : p < 6 → x.r RSP < X86.KBASE)
    (path : XSteps Invoke.program p x q z n) : Ready b t z.m := by
  induction path with
  | refl => exact h
  | step f a _ ih =>
    obtain ⟨h', sp'⟩ := step h sp (site f) a
    exact ih h' sp'

/-- Includes partial runs, whether stopped in the pushes, the guest loop,
or the epilogue. A sound incoming PSC need not be empty. -/
theorem ready_prefix {x z : XSt} {q : Int} {n : Nat}
    (h : Ready b t x.m) (sp : x.r RSP < X86.KBASE)
    (path : XSteps Invoke.program 0 x q z n) : Ready b t z.m :=
  along h (fun _ => sp) path

/-- Tenant A's staged path up to the terminal RET (not through RET). -/
theorem ready {b : ByteArray} {x z : XSt} {n : Nat}
    (h : BootCacheWalk.Ready b .a x.m) (sp : x.r RSP = 0x204ff8)
    (path : XSteps Invoke.program 0 x Guest.Low.Wrapper.exitPC z n) :
    BootCacheWalk.Ready b .a z.m :=
  ready_prefix h (by rw [sp]; decide) path

end FormLang.Architecture.ServicePilotInvokeReady
