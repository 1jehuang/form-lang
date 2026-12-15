import FormLang.Stage2.Resource
import FormLang.Backend.Rv64Proof

namespace FormLang.Stage2.SafeLink
open Isa Backend.Rv64 SelfHost.Stage1

/-- The compiler works exclusively above the 512-word UART alias. This is
stronger than the backend's generic upper bound. Neither subword transfers
nor a caller's assumption about the contents of the hole are permitted. -/
def SafeAt (N : Nat) : Instr → MSt → Prop
  | .basic (.ld _ a), s | .basic (.st a _), s => 0x1200 ≤ s.regs a ∧ s.regs a < N
  | .basic (.ldw ..), _ | .basic (.stw ..), _ => False
  | .basic (.add _ a b), s => s.regs a + s.regs b < W
  | _, _ => True

theorem SafeAt.safe {N i s} (h : SafeAt N i s) : Safe N i s := by
  cases i with
  | basic b => cases b <;> first | exact h | exact h.2 | trivial
  | _ => trivial

/-- Dynamic safety obligations on the selected path of a loop-free statement. -/
def OK : Stmt → MSt → Prop
  | .basic b, s => SafeAt Resource.memoryEnd (.basic b) s
  | .seq a b, s => OK a s ∧ OK b (lrun a s)
  | .ifz r a b, s => if s.regs r = 0 then OK a s else OK b s
  | .asm [], _ => True
  | _, _ => False

inductive Run : Stmt → MSt → MSt → Prop where
  | basic {b s} : SafeAt Resource.memoryEnd (.basic b) s → Run (.basic b) s (execB b s)
  | skip {s} : Run (.asm []) s s
  | seq {a b s t u} : Run a s t → Run b t u → Run (.seq a b) s u
  | ifz_z {r a b} {s t : MSt} : s.regs r = 0 → Run a s t → Run (.ifz r a b) s t
  | ifz_nz {r a b} {s t : MSt} : s.regs r ≠ 0 → Run b s t → Run (.ifz r a b) s t
  | w_z {r a} {s : MSt} : s.regs r = 0 → Run (.whilenz r a) s s
  | w_nz {r a} {s t u : MSt} : s.regs r ≠ 0 → Run a s t → Run (.whilenz r a) t u → Run (.whilenz r a) s u

theorem Run.lf {a : Stmt} {s : MSt} (hf : LoopFree a = true) (h : OK a s) :
    Run a s (lrun a s) := by
  induction a generalizing s with
  | basic b => exact .basic h
  | seq a b ia ib =>
    simp only [LoopFree, Bool.and_eq_true] at hf
    simp only [OK] at h
    exact .seq (ia hf.1 h.1) (ib hf.2 h.2)
  | ifz r a b ia ib =>
    simp only [LoopFree, Bool.and_eq_true] at hf
    by_cases hz : s.regs r = 0
    · simp only [OK, lrun, hz, ite_true] at h ⊢
      exact .ifz_z hz (ia hf.1 h)
    · simp only [OK, lrun, hz, ite_false] at h ⊢
      exact .ifz_nz hz (ib hf.2 h)
  | whilenz => simp [LoopFree] at hf
  | asm d => cases d with
    | nil => exact .skip
    | cons => simp [LoopFree] at hf

/-- Loop rule with a decreasing variant and a prescribed final state. -/
theorem Run.loop {r : Nat} {a : Stmt} {t : MSt} (I : Nat → MSt → Prop)
    (exit : ∀ n s, I n s → s.regs r = 0 → s = t)
    (step : ∀ n s, I n s → s.regs r ≠ 0 → ∃ u m, Run a s u ∧ m < n ∧ I m u) :
    ∀ n s, I n s → Run (.whilenz r a) s t := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro s hi
    by_cases hz : s.regs r = 0
    · rw [← exit n s hi hz]
      exact .w_z hz
    · obtain ⟨u, m, body, lt, hu⟩ := step n s hi hz
      exact .w_nz hz body (ih m lt u hu)

theorem Run.eval {a s t} (h : Run a s t) : ∃ c, Eval a s t c := by
  induction h with
  | basic => exact ⟨_, .basic⟩
  | skip => exact ⟨_, .asm .refl⟩
  | seq _ _ ia ib =>
    obtain ⟨_, ea⟩ := ia
    obtain ⟨_, eb⟩ := ib
    exact ⟨_, .seq ea eb⟩
  | ifz_z hz _ ih => obtain ⟨_, e⟩ := ih; exact ⟨_, .ifz_z hz e⟩
  | ifz_nz hz _ ih => obtain ⟨_, e⟩ := ih; exact ⟨_, .ifz_nz hz e⟩
  | w_z hz => exact ⟨_, .w_z hz⟩
  | w_nz hz _ _ ia ib =>
    obtain ⟨_, ea⟩ := ia
    obtain ⟨_, eb⟩ := ib
    exact ⟨_, .w_nz hz ea eb⟩

/-- Compose two safe segments, retaining both ISA cost and RV64 length. -/
theorem append {C N a s b t d u c₁ n₁ c₂ n₂}
    (h : SRun C N a s b t c₁ n₁) (k : SRun C N b t d u c₂ n₂) :
    SRun C N a s d u (c₁ + c₂) (n₁ + n₂) := by
  induction h with
  | refl => rw [Cost.zero_add, Nat.zero_add]; exact k
  | step hf hs safe _ ih =>
    rw [Cost.add_assoc, Nat.add_assoc]
    exact .step hf hs safe (ih k)

/-- A continuation property avoids reasoning about numerical step budgets
when linking jumps, trampolines and loop bodies. -/
def Protected (C : List Instr) (N : Nat) (p : Int) (s : MSt) : Prop :=
  ∀ {q u cost i}, Steps C p s q u cost → fetch C q = some i → SafeAt N i u

structure Path (C : List Instr) (N : Nat) (p : Int) (s : MSt) (q : Int) (t : MSt) : Prop where
  run : ∃ c n, SRun C N p s q t c n
  protect : Protected C N q t → Protected C N p s

theorem Path.closed {C N a s b t} (h : Path C N a s b t) (stop : fetch C b = none) :
    Protected C N a s := by
  apply h.protect
  intro q u cost i path read
  cases path with
  | refl => rw [stop] at read; contradiction
  | step hf _ _ => rw [stop] at hf; contradiction

theorem Path.trans {C N a s b t d u} (h : Path C N a s b t) (k : Path C N b t d u) :
    Path C N a s d u := by
  obtain ⟨_, _, x⟩ := h.run
  obtain ⟨_, _, y⟩ := k.run
  exact ⟨⟨_, _, append x y⟩, fun after => h.protect (k.protect after)⟩

theorem Path.cast {C N a s b t a' b'} (h : Path C N a s b t)
    (ha : a = a') (hb : b = b') : Path C N a' s b' t := by
  subst ha hb
  exact h

theorem single {C N p i s} (hc : CodeAt C p [i]) (safe : SafeAt N i s) :
    Path C N p s (stepI i p s).1 (stepI i p s).2.1 := by
  refine ⟨⟨_, _, .step hc.one rfl safe.safe .refl⟩, ?_⟩
  intro tail q u cost j path read
  cases path with
  | refl => cases Option.some.inj (hc.one.symm.trans read); exact safe
  | step hf hs rest =>
    cases Option.some.inj (hc.one.symm.trans hf)
    rw [hs] at tail
    exact tail rest read

private theorem widen {N b s} (room : Resource.memoryEnd ≤ N)
    (h : SafeAt Resource.memoryEnd (.basic b) s) : SafeAt N (.basic b) s := by
  cases b <;> simp only [SafeAt] at h ⊢ <;> first | exact h | exact ⟨h.1, Nat.lt_of_lt_of_le h.2 room⟩

/-- Safe structural execution links into any code image at any offset. The
branch decisions and back edges follow the compiler's actual layout. -/
theorem Run.path_of_le {a s t N C p} (h : Run a s t) (room : Resource.memoryEnd ≤ N)
    (hc : CodeAt C p (compile a)) :
    Path C N p s (p + (compile a).length) t := by
  induction h generalizing p with
  | basic safe =>
    exact (single hc (widen room safe)).cast rfl (by simp [stepI, compile])
  | skip =>
    simp only [compile, List.length_nil, Int.natCast_zero, Int.add_zero]
    exact ⟨⟨_, _, .refl⟩, id⟩
  | seq _ _ ia ib =>
    simp only [compile] at hc ⊢
    exact ((ia hc.left).trans (ib hc.right)).cast rfl (by simp; omega)
  | @ifz_z r a b s t hz _ ih =>
    simp only [compile] at hc ⊢
    have hb := single (N := N) (s := s) hc.left.left.left trivial
    simp only [stepI, hz, ite_true] at hb
    refine (hb.trans ((ih hc.right).cast ?_ rfl)).cast rfl ?_ <;> simp <;> omega
  | @ifz_nz r a b s t hz _ ih =>
    simp only [compile] at hc ⊢
    have hb := single (N := N) (s := s) hc.left.left.left trivial
    simp only [stepI, hz, ite_false] at hb
    have hj := single (N := N) (s := t) hc.left.right trivial
    simp only [stepI] at hj
    have ht := ih hc.left.left.right
    refine ((hb.trans (ht.cast ?_ rfl)).trans (hj.cast ?_ rfl)).cast rfl ?_ <;> simp <;> omega
  | @w_z r a s hz =>
    simp only [compile] at hc ⊢
    have hb := single (N := N) (s := s) hc.left.left trivial
    simp only [stepI, hz, ite_true] at hb
    exact hb.cast rfl (by simp; omega)
  | @w_nz r a s t u hz _ _ ia il =>
    have hl := il hc
    simp only [compile] at hc
    have hb := single (N := N) (s := s) hc.left.left trivial
    simp only [stepI, hz, ite_false] at hb
    have ht := ia hc.left.right
    have hj := single (N := N) (s := t) hc.right trivial
    simp only [stepI] at hj
    refine ((hb.trans (ht.cast ?_ rfl)).trans (hj.cast ?_ ?_)).trans hl <;> simp <;> omega

theorem Run.link_of_le {a s t N C p} (h : Run a s t) (room : Resource.memoryEnd ≤ N)
    (hc : CodeAt C p (compile a)) :
    ∃ c n, SRun C N p s (p + (compile a).length) t c n :=
  (h.path_of_le room hc).run

theorem Run.link {a s t C p} (h : Run a s t) (hc : CodeAt C p (compile a)) :
    ∃ c n, SRun C Resource.memoryEnd p s (p + (compile a).length) t c n :=
  h.link_of_le (Nat.le_refl _) hc

theorem Run.whole {a s t N} (h : Run a s t) (room : Resource.memoryEnd ≤ N) :
    ∃ c n, SRun (compile a) N 0 s (compile a).length t c n := by
  simpa only [Int.zero_add] using h.link_of_le room (codeAt_self _)

end FormLang.Stage2.SafeLink
