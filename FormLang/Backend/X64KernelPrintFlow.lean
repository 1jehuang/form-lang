import FormLang.Backend.X64KernelPrintCaller

/-!
# Simulate the decoded callers and track the history of each word

The projection starts just after the checked prologue. SP is constant and BP
is SP + depth. A frame word is named by its (positive) distance below BP.
Neither register is writable by a decoded body instruction. Returning calls
use a private-frame ABI summary, *not* a premise about any particular literal:
they preserve this frame and both frame registers, and can destroy both
tracked volatile registers. Non-returning calls simply end the prefix.

A store through RAX is not an ABI call. Unless its entire eight-byte span
is shown above the frame without wrap, allow it to overwrite *all* initialized
locals with arbitrary values. Writes cannot remove initialization. Other
loads, arithmetic and implicit clobbers can produce arbitrary outputs. This
is not a validity claim about those non-frame data accesses.
-/
namespace FormLang.Backend.KernelPrint.Caller

abbrev Event := Nat × Action
abbrev Trace := List Event

structure Inputs where
  ax : Nat
  di : Nat
  overwrite : Nat → Nat

structure Live where
  ax : Nat
  di : Nat
  localWord : Nat → Option Nat

def Live.start (ax di : Nat) : Live := ⟨ax, di, fun _ => none⟩

def Live.read (s : Live) (v : Nat) : Reg → Nat
  | .ax => s.ax
  | .di => s.di
  | .other => v

def Live.set (s : Live) (r : Reg) (v : Nat) : Live :=
  match r with
  | .ax => {s with ax := v}
  | .di => {s with di := v}
  | .other => s

def Clear (bp start : Nat) : Prop := bp ≤ start ∧ start + 8 ≤ 2^64
instance (bp start) : Decidable (Clear bp start) := by unfold Clear; infer_instance

/-- Intentionally total on a missing frame word. Definite initialization
must be proved before every read, even on a stopped prefix. -/
def Live.step (s : Live) (bp : Nat) (v : Inputs) : Action → Live
  | .load r k => s.set r ((s.localWord k).getD v.ax)
  | .save r k =>
    let w := s.read v.ax r
    {s with localWord := fun j => if j = k then some w else s.localWord j}
  | .lea p => {s with ax := p}
  | .clobber r => s.set r v.ax
  | .call _ => {s with ax := v.ax, di := v.di}
  | .store d => if Clear bp (s.ax+d) then s else
      {s with localWord := fun k => (s.localWord k).map (fun _ => v.overwrite k)}
  | .branch _ | .jump _ | .finish => s

/-- A trace is in most-recent-first order. The reach relation consumes actual
file bytes. No membership, certificate, provenance or successful read premise. -/
inductive Reach (image : ByteArray) (b : Body) (sp : Nat) : Nat → Live → Trace → Prop
  | first (ax di) : Reach image b sp b.entry (.start ax di) []
  | next {pc s h i q} (v : Inputs) : Reach image b sp pc s h →
      decode image pc = some i → q ∈ i.edges pc →
      Reach image b sp q (s.step (sp+b.depth) v i.act) ((pc,i.act)::h)

/-- Only retain a known pointer together with the precise LEA, copies and
reloads that delivered it. Unknown is different from an uninitialized slot. -/
structure Origin where
  ptr : Nat
  chain : Trace
  deriving DecidableEq, Repr

abbrev Tag := Option Origin
abbrev Slots := List (Nat × Tag)

structure Marks where
  ax : Tag
  di : Tag
  slots : Slots
  deriving DecidableEq, Repr

def Marks.start : Marks := ⟨none,none,[]⟩

def Marks.read (a : Marks) : Reg → Tag
  | .ax => a.ax
  | .di => a.di
  | .other => none

def Marks.set (a : Marks) (r : Reg) (t : Tag) : Marks :=
  match r with
  | .ax => {a with ax := t}
  | .di => {a with di := t}
  | .other => a

def mark (e : Event) (t : Tag) : Tag := t.map fun x => {x with chain := e::x.chain}

def replaceSlot (ws : Slots) (k : Nat) (t : Tag) : Slots :=
  (k,t) :: ws.filter (fun x => x.1 != k)

def forget (ws : Slots) : Slots := ws.map fun x => (x.1, none)

def above (t : Tag) (d : Nat) := t.any fun x => decide (Clear stackTop (x.ptr+d))

def Marks.step (a : Marks) (pc : Nat) : Action → Marks
  | .load r k => a.set r (mark (pc,.load r k) ((a.slots.lookup k).getD none))
  | .save r k => {a with slots := replaceSlot a.slots k (mark (pc,.save r k) (a.read r))}
  | .lea p => {a with ax := some ⟨p,[(pc,.lea p)]⟩}
  | .clobber r => a.set r none
  | .call _ => {a with ax := none, di := none}
  | .store d => if above a.ax d then a else {a with slots := forget a.slots}
  | .branch _ | .jump _ | .finish => a

/-- All tags refer to actual earlier events of *this* path in the right order.
The tag may be unknown, but every present slot must already contain a word. -/
def Was (h : Trace) (t : Tag) (v : Nat) : Prop :=
  ∀ x, t = some x → v = x.ptr ∧ x.chain.Sublist h

structure Sim (h : Trace) (a : Marks) (s : Live) : Prop where
  ax : Was h a.ax s.ax
  di : Was h a.di s.di
  slots : ∀ k t, a.slots.lookup k = some t → ∃ v, s.localWord k = some v ∧ Was h t v

variable {h : Trace} {a : Marks} {s : Live} {e : Event} {t : Tag} {v : Nat}

private theorem unknown : Was h none v := by intro x eq; contradiction

theorem Was.later (p : Was h t v) : Was (e::h) t v := by
  intro x eq
  exact ⟨(p x eq).1, (p x eq).2.cons e⟩

theorem Was.copy (p : Was h t v) : Was (e::h) (mark e t) v := by
  intro x eq
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp eq
  exact ⟨(p y hy).1, (p y hy).2.cons_cons e⟩

theorem Sim.start (x y) : Sim [] Marks.start (.start x y) :=
  ⟨unknown, unknown, by intro _ _ empty; contradiction⟩

theorem Sim.later (p : Sim h a s) : Sim (e::h) a s := by
  refine ⟨p.ax.later, p.di.later, ?_⟩
  intro k tag atK
  obtain ⟨w,word,prior⟩ := p.slots k tag atK
  exact ⟨w,word,prior.later⟩

private theorem Sim.set (p : Sim h a s) (r : Reg) (value : Was h t v) :
    Sim h (a.set r t) (s.set r v) := by
  cases r
  · exact ⟨value,p.di,p.slots⟩
  · exact ⟨p.ax,value,p.slots⟩
  · exact p

private theorem Sim.read (p : Sim h a s) (r : Reg) (n : Nat) : Was h (a.read r) (s.read n r) := by
  cases r
  · exact p.ax
  · exact p.di
  · exact unknown

private theorem Sim.get (p : Sim h a s) (k n : Nat) :
    Was h ((a.slots.lookup k).getD none) ((s.localWord k).getD n) := by
  cases eq : a.slots.lookup k with
  | none => exact unknown
  | some tag =>
    obtain ⟨w,word,was⟩ := p.slots k tag eq
    rw [word]
    exact was

private theorem lookup_filter (ws : Slots) {j k : Nat} (ne : j ≠ k) :
    (ws.filter (fun x => x.1 != k)).lookup j = ws.lookup j := by
  induction ws with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨i,tag⟩ := x
    by_cases same : i = k
    · subst i; simp [List.lookup_cons,beq_eq_false_iff_ne.mpr ne,ih]
    · simp [List.lookup_cons,same,ih]

private theorem lookup_replace (ws : Slots) (k j : Nat) (tag : Tag) :
    (replaceSlot ws k tag).lookup j = if j = k then some tag else ws.lookup j := by
  by_cases eq : j = k
  · simp [replaceSlot,eq]
  · simp [replaceSlot,List.lookup_cons,eq,beq_eq_false_iff_ne.mpr eq,lookup_filter ws eq]

private theorem lookup_forget (ws : Slots) (k : Nat) :
    (forget ws).lookup k = (ws.lookup k).map (fun _ => none) := by
  induction ws with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨i,tag⟩ := x
    unfold forget at *
    simp only [List.map_cons,List.lookup_cons,ih]
    split <;> rfl

private theorem Sim.save (p : Sim h a s) (pc k : Nat) (r : Reg) (z : Inputs) (bp : Nat) :
    Sim ((pc,.save r k)::h) (a.step pc (.save r k)) (s.step bp z (.save r k)) := by
  refine ⟨p.ax.later,p.di.later,?_⟩
  intro j tag present
  simp only [Marks.step, Live.step, lookup_replace] at present ⊢
  by_cases eq : j = k
  · rw [ite_eq_left eq] at present ⊢
    cases present
    exact ⟨_,rfl,(p.read r z.ax).copy⟩
  · rw [ite_eq_right eq] at present ⊢
    obtain ⟨w,word,prior⟩ := p.slots _ _ present
    exact ⟨w,word,prior.later⟩

private theorem Sim.above (p : Sim h a s) {bp d : Nat} (top : bp ≤ stackTop)
    (yes : above a.ax d = true) : Clear bp (s.ax+d) := by
  simp only [Caller.above, Option.any_eq_true] at yes
  obtain ⟨x,hx,clear⟩ := yes
  have ge := of_decide_eq_true clear
  rw [(p.ax x hx).1]
  exact ⟨Nat.le_trans top ge.1,ge.2⟩

private theorem Sim.store (p : Sim h a s) (pc d : Nat) (z : Inputs) {bp}
    (top : bp ≤ stackTop) :
    Sim ((pc,.store d)::h) (a.step pc (.store d)) (s.step bp z (.store d)) := by
  simp only [Marks.step, Live.step]
  split
  · rename_i clear
    rw [ite_eq_left (p.above top clear)]
    exact p.later
  · split
    all_goals
      refine ⟨p.ax.later,p.di.later,?_⟩
      intro k tag present
      rw [lookup_forget] at present
      obtain ⟨other,atK,rfl⟩ := Option.map_eq_some_iff.mp present
      obtain ⟨w,word,_⟩ := p.slots _ _ atK
    · exact ⟨_,word,unknown⟩
    · exact ⟨z.overwrite k,by simp [word],unknown⟩

/-- One simulation step for arbitrary branch outcomes, external returns,
opaque loads, arithmetic results and possible non-frame store interference. -/
theorem Sim.step (p : Sim h a s) (pc : Nat) (op : Action) (z : Inputs) {bp}
    (top : bp ≤ stackTop) :
    Sim ((pc,op)::h) (a.step pc op) (s.step bp z op) := by
  cases op with
  | load r k => exact p.later.set r (p.get k z.ax).copy
  | save r k => exact p.save pc k r z bp
  | lea ptr =>
    refine ⟨?_,p.di.later,p.later.slots⟩
    intro x eq
    cases eq
    exact ⟨rfl,(List.nil_sublist h).cons_cons _⟩
  | clobber r => exact p.later.set r unknown
  | call _ => exact ⟨unknown,unknown,p.later.slots⟩
  | store d => exact p.store pc d z top
  | branch _ | jump _ | finish => exact p.later

end FormLang.Backend.KernelPrint.Caller
