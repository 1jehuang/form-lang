import FormLang.ISA
import FormLang.Lemmas
import FormLang.Gap

/-!
# `snapshot`, proven on the ISA model

The spec page's running example. A workspace of any size is mapped under one
top-level page-table entry, at `PT + p`. A snapshot marks that entry read-only
(copy-on-write) and makes the TLB coherent, so later writes fault and copy
lazily. Shipped code (RV64):

    li  x1, PT+p
    li  x2, RO
    sd  x2, 0(x1)
    sfence.vma

Proven, with no assumptions beyond the ISA model:
* it meets the spec from every state;
* exact cost: 4 instructions, 1 cache line, 0 loads (zero bytes copied),
  1 page-table write, 1 TLB flush, independent of workspace size;
* lower bound over **every** program on the machine: whenever the entry is not yet
  read-only and is cached in the TLB, any correct program needs ≥ 1 flush, ≥ 1
  page-table write, ≥ 1 cache line, and ≥ 2 instructions;
* hence flushes, page-table writes, cache lines, and loads are **optimal**, and the
  only gap is 2 instructions (the address and value setup).
-/

namespace FormLang.ISA.Snapshot

def RO : Nat := 1

def code (p : Nat) : Prog Insn MSt :=
  .seq (.op (.li 1 (PT + p))) (.seq (.op (.li 2 RO)) (.seq (.op (.sd 1 2)) (.op .sfence)))

def Coherent (s : MSt) (p : Nat) : Prop := s.tlb p = none ∨ s.tlb p = some (s.mem (PT + p))

/-- After the snapshot, the workspace entry is read-only and the TLB agrees. -/
def spec (p : Nat) : MSt → MSt → Prop := fun _ s' => s'.mem (PT + p) = RO ∧ Coherent s' p

theorem meets (p : Nat) : Meets Machine (spec p) (code p) := by
  intro s
  refine ⟨?_, Or.inl rfl⟩
  simp [post, code, exec, seqC, step, upd]

theorem cost_exact (p : Nat) (s : MSt) : cost Machine (code p) s = cv 4 1 0 1 1 := by
  apply Cost.ext; funext r
  have : PT ≤ PT + p := Nat.le_add_right _ _
  cases r <;> simp [cost, code, exec, seqC, step, cv, upd, this]

/-- States where a snapshot has real work to do. -/
def Needed (p : Nat) (s : MSt) : Prop := s.mem (PT + p) ≠ RO ∧ s.tlb p = some (s.mem (PT + p))

theorem needs_flush (p : Nat) (Q : Prog Insn MSt) (hQ : Meets Machine (spec p) Q) (s : MSt)
    (hs : Needed p s) : 1 ≤ (cost Machine Q s).get .flush := by
  apply Nat.pos_of_ne_zero; intro h0
  have htlb := zero_preserves step .flush (fun a b => b.tlb = a.tlb) (fun _ => rfl)
    (fun _ _ _ h1 h2 => h2.trans h1) (fun o s h => noflush_tlb o s h) Q s h0
  obtain ⟨hro, hco⟩ := hQ s
  have hpost : (post Machine Q s).tlb p = some (s.mem (PT + p)) := by
    show (exec step Q s).1.tlb p = _; rw [htlb]; exact hs.2
  rcases hco with h | h
  · rw [hpost] at h; cases h
  · rw [hpost, hro] at h; exact hs.1 (Option.some.inj h)

theorem needs_ptWrite (p : Nat) (Q : Prog Insn MSt) (hQ : Meets Machine (spec p) Q) (s : MSt)
    (hs : Needed p s) : 1 ≤ (cost Machine Q s).get .ptWrite := by
  apply Nat.pos_of_ne_zero; intro h0
  have hpt := zero_preserves step .ptWrite (fun a b => ∀ x, PT ≤ x → b.mem x = a.mem x)
    (fun _ _ _ => rfl) (fun _ _ _ h1 h2 x hx => (h2 x hx).trans (h1 x hx))
    (fun o s h => noptw_pt o s h) Q s h0
  have := (hQ s).1
  rw [show (post Machine Q s).mem (PT + p) = s.mem (PT + p) from hpt _ (Nat.le_add_right _ _)] at this
  exact hs.1 this

theorem needs_line (p : Nat) (Q : Prog Insn MSt) (hQ : Meets Machine (spec p) Q) (s : MSt)
    (hs : Needed p s) : 1 ≤ (cost Machine Q s).get .line :=
  Nat.le_trans (needs_ptWrite p Q hQ s hs)
    (dominated step (g := fun c => c.get Res.line) (h := fun c => c.get Res.ptWrite)
      (additive_get _) (additive_get _) ptw_le_line Q s)

/-- Every instruction is at most one flush or one page-table write. -/
theorem fp_le_insn (o : Insn) (s : MSt) :
    (step o s).2.get .flush + (step o s).2.get .ptWrite ≤ (step o s).2.get .insn := by
  cases o <;> simp only [step, cv] <;> (try split) <;> omega

theorem needs_insn (p : Nat) (Q : Prog Insn MSt) (hQ : Meets Machine (spec p) Q) (s : MSt)
    (hs : Needed p s) : 2 ≤ (cost Machine Q s).get .insn := by
  have := dominated step (g := fun c => c.get Res.insn)
    (h := fun c => c.get Res.flush + c.get Res.ptWrite)
    (additive_get _) (additive_add (additive_get _) (additive_get _)) fp_le_insn Q s
  have h1 := needs_flush p Q hQ s hs
  have h2 := needs_ptWrite p Q hQ s hs
  show 2 ≤ (exec step Q s).2.get .insn
  simp only [cost] at h1 h2
  omega

/-- The lower bound, as a `LowerBound` over all programs on the machine. -/
def lb (p : Nat) (s : MSt) : Cost Res :=
  if s.mem (PT + p) ≠ RO ∧ s.tlb p = some (s.mem (PT + p)) then cv 2 1 0 1 1 else 0

theorem lowerBound (p : Nat) : LowerBound Machine (spec p) (lb p) := by
  intro Q hQ s r
  unfold lb
  split
  · rename_i hs
    cases r
    · exact needs_insn p Q hQ s hs
    · exact needs_line p Q hQ s hs
    · exact Nat.zero_le _
    · exact needs_ptWrite p Q hQ s hs
    · exact needs_flush p Q hQ s hs
  · exact Nat.zero_le _

/-- **Optimal per resource**: on every state where a snapshot is needed, flushes,
page-table writes, cache lines, and loads equal the proven minimum over all
programs. -/
theorem optimal_resources (p : Nat) (s : MSt) (hs : Needed p s) (r : Res) (hr : r ≠ .insn) :
    (cost Machine (code p) s).get r = (lb p s).get r := by
  have hs' : s.mem (PT + p) ≠ RO ∧ s.tlb p = some (s.mem (PT + p)) := hs
  rw [cost_exact]; unfold lb; simp only [hs', ne_eq, not_false_eq_true, and_self, ite_true]; cases r <;> simp_all [cv]

/-- The gap: where work is needed, exactly 2 instructions and nothing else. -/
def gapFn (p : Nat) (s : MSt) : Cost Res :=
  if s.mem (PT + p) ≠ RO ∧ s.tlb p = some (s.mem (PT + p)) then cv 2 0 0 0 0 else cv 4 1 0 1 1

theorem gap (p : Nat) : WithinGap Machine (code p) (lb p) (gapFn p) := by
  intro s r; rw [cost_exact]; unfold lb gapFn; split <;> cases r <;> simp [cv]

/-! ## The VM layer callers see

Callers never read the four instructions above. They see a one-operation
interface whose cost model is the vector proven here, and `compile_sim` makes
every caller's cost on the machine exactly what this model says. -/

inductive VMOp | snapshot

def VM (_p : Nat) : Iface Res where
  Op := VMOp
  St := Nat
  step | .snapshot, _ => (RO, cv 4 1 0 1 1)

def vmImpl (p : Nat) : Impl (VM p) Machine where
  abs t := t.mem (PT + p)
  code | .snapshot => code p
  exact o t := by
    cases o
    exact ⟨(meets p t).1, cost_exact p t⟩

/-- Any caller program, compiled to the machine, costs exactly its VM-level cost. -/
theorem caller_cost (p : Nat) (P : Prog VMOp Nat) (t : MSt) :
    cost Machine ((vmImpl p).compile P) t = cost (VM p) P (t.mem (PT + p)) :=
  (vmImpl p).cost_compile P t

end FormLang.ISA.Snapshot
