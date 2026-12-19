import FormLang.Machine.Admission
import FormLang.Machine.BeforeFrame
import FormLang.Machine.PushGuard

/-! A control invariant *read from the current stack bytes*, not a separate
shadow implementation of RET. The upper bound excludes the 22-word user
trap frame on kernelTrap entries. Code may update the entire trap frame. -/
namespace FormLang.Machine.Spine
open Proc GateOrigins

abbrev Sizes := String → Nat

def Sized (k : Kernel.Image) (sz : Sizes) : Prop :=
  ∀ s ∈ k.sites, SlotFit.bounded (sz s.owner) s.stmt = true

def floor : Nat := 0x12d000
def Ceiling (top : Nat) := top = 0x16d000 ∨ top = 0x16cf50

def Layout (top slots : Nat) (bp sp : Word) :=
  floor ≤ sp.toNat ∧ sp.toNat + (frameSize slots).toNat = bp.toNat ∧ bp.toNat + 16 ≤ top

def prev (m : RAM) (bp : Word) := readLE m bp 8
def cont (m : RAM) (bp : Word) := (readLE m (bp+8) 8).toNat

/-- Tie each saved link to the *actual* entry of the procedure whose
    frame this is. The charge at an entry is then available throughout
    the body, including across unbounded numbers of nested returns. -/
def Owner (k : Kernel.Image) (name : String) (p : Nat) : Prop :=
  ∃ d ∈ k.sites, d.owner = name ∧ d.pc = p ∧ ∃ a n, d.stmt = .enter a n

/-- The last index is the physical destination of the innermost CALL. -/
inductive Back (k : Kernel.Image) (sz : Sizes) (top : Nat) (m : RAM) :
    Word → Word → Nat → Nat → Prop where
  | start (bp : Word) : top = 0x16d000 → Back k sz top m bp 0x16d000 0x10020b k.start
  | trap (bp : Word) : top = 0x16cf50 → Back k sz top m bp 0x16cf50 0x1004bd k.trap
  | call {s : Site} {q : Nat} {vs : List Val} {bp sp : Word} {prior : Nat} :
      s ∈ k.sites → s.stmt = .call q vs → Layout top (sz s.owner) bp sp →
      Owner k s.owner prior →
      Back k sz top m (prev m bp) (bp+8+8) (cont m bp) prior →
      Back k sz top m bp sp s.fall q

def Incoming (k : Kernel.Image) (sz : Sizes) (top : Nat) (g : Frame) (q : Nat) : Prop :=
  floor ≤ g.sp.toNat ∧ g.sp.toNat + 8 ≤ top ∧
    Back k sz top g.mem g.bp (g.sp+8) (readLE g.mem g.sp 8).toNat q

def Active (k : Kernel.Image) (sz : Sizes) (top : Nat) (g : Frame) (name : String) : Prop :=
  Layout top (sz name) g.bp g.sp ∧
    ∃ prior, Owner k name prior ∧ Back k sz top g.mem (prev g.mem g.bp) (g.bp+8+8) (cont g.mem g.bp) prior

def FrameAt (k : Kernel.Image) (sz : Sizes) (top : Nat) (g : Frame) : Route → Prop
  | .site s => match s.stmt with
    | .enter .. => Incoming k sz top g s.pc
    | _ => Active k sz top g s.owner
  | .port o => Incoming k sz top g (o.pc k.raw)
  | .startReturn => g.sp = 0x16d000
  | .trapReturn => g.sp = 0x16cf50

def Visible (x : Out) : Route → Prop
  | .site s => Observable.Visible s x
  | .port o => Ports.Visible o x
  | _ => True

structure At (k : Kernel.Image) (sz : Sizes) (top : Nat) (x : Out) (r : Route) : Prop where
  valid : Valid k r
  pc : x.pc = r.pc k.raw
  visible : Visible x r
  frame : FrameAt k sz top x.frame r

/-- The only dynamic store exclusion needed for an ordinary body is its
explicit pointer writes. Slot stores are handled by the admitted bounds. -/
def Allowed (f : File) (top : Nat) (g : Frame) (s : Stmt) : Prop :=
  match s with
  | .enter _ n => floor + 8 + (frameSize n).toNat ≤ g.sp.toNat
  | .call .. => floor + 8 ≤ g.sp.toNat
  | _ => ∀ a : Word, (g.bp.toNat ≤ a.toNat ∧ a.toNat < top) ∨
      (0x100000 ≤ a.toNat ∧ a.toNat < (text f).limit) → Footprint.Away s g a

def Same (lo hi : Nat) (m n : RAM) :=
  ∀ a : Word, lo ≤ a.toNat → a.toNat < hi → n a = m a

variable {k : Kernel.Image} {sz : Sizes} {top : Nat} {m n : RAM}

theorem Ceiling.small (h : Ceiling top) : top ≤ 0x16d000 := by
  rcases h with rfl | rfl <;> decide

theorem Same.read {lo : Nat} {p : Word} (h : Same lo top m n) (sm : Ceiling top)
    (l : lo ≤ p.toNat) (u : p.toNat + 8 ≤ top) : readLE n p 8 = readLE m p 8 := by
  have top' := sm.small
  suffices ∀ d (q : Word), lo ≤ q.toNat → q.toNat + d ≤ top → readLE n q d = readLE m q d from
    this _ _ l u
  intro d
  induction d with
  | zero => intros; rfl
  | succ d ih =>
    intro q a b
    rw [readLE, readLE, h _ a (by omega), ih]
    all_goals rw [UInt64.toNat_add]; change _ ≤ _; simp only [UInt64.toNat_one]; omega

theorem Same.saved {lo : Nat} {bp : Word} (h : Same lo top m n) (sm : Ceiling top)
    (l : lo ≤ bp.toNat) (u : bp.toNat + 16 ≤ top) :
    prev n bp = prev m bp ∧ cont n bp = cont m bp := by
  have top' := sm.small
  have p : (bp+8).toNat = bp.toNat + 8 := by rw [UInt64.toNat_add]; simp; omega
  exact ⟨h.read sm l (by omega),congrArg UInt64.toNat (h.read (p := bp+8) sm (by omega) (by omega))⟩

theorem Back.keep {bp sp : Word} {pc q} (old : Back k sz top m bp sp pc q)
    (sm : Ceiling top) (h : Same sp.toNat top m n) : Back k sz top n bp sp pc q := by
  induction old with
  | start bp t => exact .start bp t
  | trap bp t => exact .trap bp t
  | @call s q vs bp sp prior ms cs lay owner _ ih =>
    refine .call (prior := prior) ms cs lay owner ?_
    obtain ⟨_,size,hi⟩ := lay
    have bound := sm.small
    obtain ⟨prevEq,retEq⟩ := h.saved (bp := bp) sm (by omega) hi
    rw [prevEq,retEq]
    apply ih
    intro a ha
    simp only [UInt64.toNat_add,UInt64.toNat_ofNat] at ha
    exact h a (by omega)

end FormLang.Machine.Spine
