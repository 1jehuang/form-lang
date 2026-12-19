import FormLang.Backend.X64TsoCfgGpMemory

/-!
Source-side admission for GP word windows. No byte traces or runtime attempt
predicates occur in the checker. A single upper bound for each register is
checked across the whole CFG, not just along one test path. Loads must allow
an arbitrary 64-bit result because foreign writes need not preserve values.
-/
namespace FormLang.Backend.X64.TsoCfg.Gp.Alloc.Authority
open Isa Sys.Tso Fenced
open TsoRefine (File va view)

/-- Counts of readable and writable source words starting at index zero.
A zero count forbids that direction. Only the read window needs initialization. -/
structure Window where
  reads : Nat
  writes : Nat

def Window.count (w : Window) (write : Bool) := if write then w.writes else w.reads

def Window.Fits (w : Window) (g : Nat) : Prop := ∀ write, g + 8 * w.count write ≤ W64

/-- Indexed by the source PC before the operation. No execution premise. -/
def InBounds (w : Window) (t : Control.Cpu) : Prop :=
  ∀ write a r, t.image[t.pc]? = some (access write a r) → t.regs a < w.count write

/-- A separate source-level obligation from numeric `Gp.Safe`. Programs
outside the static checker can instead use their own inductive invariants. -/
def Confined (w : Window) (s : Control.Machine) : Prop :=
  ∀ ss, Prefix.Trace SourceStep s ss → ∀ d ∈ ss, ∀ t ∈ d.cpus, InBounds w t

theorem confined_of_inv {w s} (I : Control.Machine → Prop) (init : I s)
    (step : ∀ {d e}, I d → SourceStep d e → I e)
    (bound : ∀ {d}, I d → ∀ t ∈ d.cpus, InBounds w t) : Confined w s := by
  intro ss path
  induction path with
  | stop => intro d hd; cases List.mem_singleton.mp hd; exact bound init
  | next event _ ih =>
    intro d hd
    rcases List.mem_cons.mp hd with rfl | hd
    · exact bound init
    · exact ih (step init event) d hd

/-- Only operands needed for value and address bounds are tracked. Branches
may test anything since every slot, including every back edge, is checked. -/
private def inputs : Control.Instr → List Nat
  | .effect (.basic (.ld _ a)) => [a]
  | .effect (.basic (.st a b)) | .effect (.basic (.add _ a b)) => [a,b]
  | _ => []

private def accepts (w : Window) (cap : File) : Control.Instr → Bool
  | .effect (.basic (.li d v)) => decide (v ≤ cap d ∧ v < W64)
  | .effect (.basic (.add d a b)) =>
      decide (cap a + cap b ≤ cap d ∧ cap a + cap b < W64)
  | .effect (.basic (.ld d a)) => decide (cap a < w.reads ∧ W64 - 1 ≤ cap d)
  | .effect (.basic (.st a b)) => decide (cap a < w.writes ∧ cap b < W64)
  | .effect (.basic .fence) | .effect .mfence | .branchZero .. | .jump _ => true
  | _ => false

/-- Finite source check. `cap r` is an inclusive upper bound, not a promise:
check the entry values and every possible assignment to those registers.
Neither memory contents nor the outcome of any target operation are inputs. -/
def check (w : Window) (cap : File) (s : Control.Machine) : Bool :=
  s.cpus.all fun t => t.image.all fun i =>
    accepts w cap i && (inputs i).all fun a => decide (t.regs a ≤ cap a)

private def Bounded (p : List Control.Instr) (cap r : File) : Prop :=
  ∀ i ∈ p, ∀ a ∈ inputs i, r a ≤ cap a

private theorem Bounded.update {p cap r d v} (regs : Bounded p cap r) (fits : v ≤ cap d) :
    Bounded p cap (upd r d v) := by
  intro i hi a ha
  unfold upd
  split
  · subst a; exact fits
  · exact regs i hi a ha

private structure Checked (w : Window) (cap : File) (t : Control.Cpu) : Prop where
  code : ∀ i ∈ t.image, accepts w cap i
  regs : Bounded t.image cap t.regs
  words : ∀ e ∈ t.buf, e.2 < W64

private def Inv (w : Window) (cap : File) (s : Control.Machine) : Prop :=
  (∀ p, s.mem p < W64) ∧ ∀ t ∈ s.cpus, Checked w cap t

private theorem initial {w cap g s m} (entry : Entry g s m) (ok : check w cap s) :
    Inv w cap s := by
  refine ⟨fun p => ?_,fun t ht => ?_⟩
  · rw [entry.memory]
    exact entry.words (va g p) (by have := entry.aligned; unfold va; omega)
  · have flags := List.all_eq_true.mp (List.all_eq_true.mp ok t ht)
    simp only [Bool.and_eq_true] at flags
    refine ⟨fun i hi => (flags i hi).1,fun i hi a ha => ?_,
      by rw [entry.empty t ht]; simp⟩
    exact of_decide_eq_true (List.all_eq_true.mp (flags i hi).2 a ha)

private theorem Checked.preserve {w cap t m u n} (h : Checked w cap t) (mem : ∀ p, m p < W64)
    (act : Control.Local t m u n) : (∀ p, n p < W64) ∧ Checked w cap u := by
  cases act with
  | branch | jump => exact ⟨mem,h.code,h.regs,h.words⟩
  | flush =>
    refine ⟨fun p => ?_,h.code,h.regs,fun e he => h.words e (.tail _ he)⟩
    unfold upd; split
    · exact h.words _ (.head _)
    · exact mem p
  | @effect p pc r b m o r' b' n site act =>
    have ok := h.code _ (List.mem_of_getElem? site)
    have input := h.regs _ (List.mem_of_getElem? site)
    cases o with
    | basic ins =>
      cases ins <;> simp only [accepts,decide_eq_true_eq,Bool.false_eq_true] at ok
      all_goals try contradiction
      case li => cases act; exact ⟨mem,h.code,h.regs.update ok.1,h.words⟩
      case add =>
        cases act
        exact ⟨mem,h.code,h.regs.update (Nat.le_trans
          (Nat.add_le_add (input _ (.head _)) (input _ (.tail _ (.head _)))) ok.1),h.words⟩
      case ld d a =>
        cases act
        have small : readB b m (r a) < W64 := readB_bound h.words mem
        exact ⟨mem,h.code,h.regs.update (Nat.le_trans (by omega) ok.2),h.words⟩
      case st =>
        cases act
        refine ⟨mem,h.code,h.regs,fun e he => ?_⟩
        rcases List.mem_append.mp he with old | last
        · exact h.words e old
        · cases List.mem_singleton.mp last
          exact Nat.lt_of_le_of_lt (input _ (.tail _ (.head _))) ok.2
      case fence => cases b <;> cases act; exact ⟨mem,h.code,h.regs,h.words⟩
    | mfence => cases b <;> cases act; exact ⟨mem,h.code,h.regs,h.words⟩
    | _ => contradiction

private theorem step {w cap s d} (h : Inv w cap s) (act : SourceStep s d) : Inv w cap d := by
  rcases act with (rfl | ⟨i,hi,t,m,localStep,rfl⟩) | ⟨cpus,words⟩
  · exact h
  · obtain ⟨mem,post⟩ := (h.2 _ (List.getElem_mem hi)).preserve h.1 localStep
    refine ⟨mem,fun u hu => ?_⟩
    rcases List.mem_or_eq_of_mem_set hu with old | rfl
    · exact h.2 _ old
    · exact post
  · exact ⟨words,by rw [cpus]; exact h.2⟩

private theorem Checked.bound {w cap t} (h : Checked w cap t) : InBounds w t := by
  intro write a r site
  have code := h.code _ (List.mem_of_getElem? site)
  have regs := h.regs _ (List.mem_of_getElem? site)
  cases write <;> exact Nat.lt_of_le_of_lt (regs _ (.head _)) (of_decide_eq_true code).1

private theorem Checked.fit {w cap g t m} (h : Checked w cap t) (mem : ∀ p, m p < W64)
    (room : w.Fits g) : Fits g t m := by
  intro o site
  have ok := h.code _ (List.mem_of_getElem? site)
  have input := h.regs _ (List.mem_of_getElem? site)
  have address : ∀ write a r, t.image[t.pc]? = some (access write a r) →
      va g (t.regs a) + 7 < W64 := by
    intro write a r fetched
    have := h.bound write a r fetched
    have := room write
    unfold va; omega
  cases o with
  | basic ins =>
    cases ins <;> simp only [accepts,decide_eq_true_eq,Bool.false_eq_true] at ok
    all_goals try contradiction
    case li => exact ⟨trivial,ok.2⟩
    case add => exact ⟨trivial,Nat.lt_of_le_of_lt
      (Nat.add_le_add (input _ (.head _)) (input _ (.tail _ (.head _)))) ok.2⟩
    case ld d a => exact ⟨trivial,address false a d site,readB_bound h.words mem⟩
    case st a b => exact ⟨trivial,address true a b site,
      Nat.lt_of_le_of_lt (input _ (.tail _ (.head _))) ok.2⟩
    case fence => exact ⟨trivial,trivial⟩
  | mfence => exact ⟨trivial,trivial⟩
  | _ => contradiction

/-- The entry and window need only be checked once. This proves the original
`Safe` obligation as well as confinement, including for unbounded loops,
forwarding, delayed publication and arbitrary foreign 64-bit updates. -/
theorem check_sound {w cap g s m} (entry : Entry g s m) (room : w.Fits g)
    (ok : check w cap s) : Safe g s ∧ Confined w s := by
  have init := initial entry ok
  exact ⟨safe_of_inv _ init step (fun h t ht => (h.2 t ht).fit h.1 room),
    confined_of_inv _ init step (fun h t ht => (h.2 t ht).bound)⟩

end FormLang.Backend.X64.TsoCfg.Gp.Alloc.Authority
