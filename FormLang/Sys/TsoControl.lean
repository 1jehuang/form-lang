import FormLang.Sys.Tso

/-! Static-PC control for the existing TSO data effects. Code is immutable,
branches inspect saved registers and every effect/control/flush is separately
scheduled. This is an operational source extension, not x64 branch decoding,
SC loop reduction or an implicit fairness contract. -/
namespace FormLang.Sys.Tso.Control
open Isa

inductive Instr where
  | effect (op : TOp)
  | branchZero (reg target : Nat)
  | jump (target : Nat)

structure Cpu where
  image : List Instr
  pc : Nat := 0
  regs : Nat → Nat := fun _ => 0
  buf : List (Nat × Nat) := []

structure Machine where
  cpus : List Cpu
  mem : Nat → Nat := fun _ => 0

inductive Local : Cpu → (Nat → Nat) → Cpu → (Nat → Nat) → Prop where
  | effect {p pc r b m o r' b' n} : p[pc]? = some (.effect o) →
      exec1 o r b m = some (r',b',n) →
      Local ⟨p,pc,r,b⟩ m ⟨p,pc+1,r',b'⟩ n
  | branch {p pc r b m a target} : p[pc]? = some (.branchZero a target) →
      Local ⟨p,pc,r,b⟩ m ⟨p,if r a = 0 then target else pc+1,r,b⟩ m
  | jump {p pc r b m target} : p[pc]? = some (.jump target) →
      Local ⟨p,pc,r,b⟩ m ⟨p,target,r,b⟩ m
  | flush {p pc r a v b m} :
      Local ⟨p,pc,r,(a,v)::b⟩ m ⟨p,pc,r,b⟩ (upd m a v)

def Step (x y : Machine) : Prop := ∃ i, ∃ h : i < x.cpus.length, ∃ u n,
  Local x.cpus[i] x.mem u n ∧ y = ⟨x.cpus.set i u,n⟩

inductive Run : Machine → Machine → Prop where
  | refl (x) : Run x x
  | step {x y z} : Step x y → Run y z → Run x z

/-- Exact relationship to the existing data model, for any future dynamic
suffix. Effects use its `exec1`, flushes use its FIFO rule and control stutters.
The suffix is not claimed to equal the static CFG or to bound loop length. -/
theorem Local.replay {u m v n} (h : Local u m v n) (tail : List TOp) :
    ∃ head, ((head = tail ∧ u.regs = v.regs ∧ u.buf = v.buf ∧ m = n) ∨
      TStep ⟨head,u.regs,u.buf⟩ m ⟨tail,v.regs,v.buf⟩ n) := by
  cases h with
  | effect _ h => exact ⟨_,.inr (.exec h)⟩
  | branch => exact ⟨tail,.inl ⟨rfl,rfl,rfl,rfl⟩⟩
  | jump => exact ⟨tail,.inl ⟨rfl,rfl,rfl,rfl⟩⟩
  | flush => exact ⟨tail,.inr .flush⟩

theorem Local.image {u m v n} (h : Local u m v n) : v.image = u.image := by
  cases h <;> rfl

/-- The control extension and old finite-path model agree on all data state.
Programs are deliberately omitted: a finite dynamic path is reconstructed. -/
structure DataMatch (c : Cfg) (x : Machine) : Prop where
  mem : c.mem = x.mem
  len : c.ths.length = x.cpus.length
  cpu : ∀ i (hc : i < c.ths.length) (hx : i < x.cpus.length),
    c.ths[i].regs = x.cpus[i].regs ∧ c.ths[i].buf = x.cpus[i].buf

/-- Backward synthesis of the dynamic effect path for one actual control step.
No future control decisions or memory values are guessed by the semantics. -/
theorem step_project {x y d} (act : Step x y) (rel : DataMatch d y) :
    ∃ c, DataMatch c x ∧ (c = d ∨ Tso.Step c d) := by
  obtain ⟨i,hi,u,n,act,rfl⟩ := act
  have hc : i < d.ths.length := by simpa [rel.len] using hi
  have hu := rel.cpu i hc (by simpa using hi)
  dsimp only [Machine.cpus] at hu
  rw [List.getElem_set_self] at hu
  obtain ⟨head,event⟩ := act.replay d.ths[i].prog
  let t : Th := ⟨head,x.cpus[i].regs,x.cpus[i].buf⟩
  let c : Cfg := ⟨d.ths.set i t,x.mem⟩
  have matchData : DataMatch c x := by
    refine ⟨rfl,by simpa [c] using rel.len,?_⟩
    intro j hj hx
    simp only [c,List.length_set] at hj
    by_cases e : i = j
    · subst j; simp [c,t]
    · have h := rel.cpu j hj (by simpa using hx)
      simpa [c,List.getElem_set_ne e] using h
  refine ⟨c,matchData,?_⟩
  rcases event with ⟨he,hr,hb,hm⟩ | event
  · left
    have eq : t = d.ths[i] := by
      have rr := hu.1.trans hr.symm
      have bb := hu.2.trans hb.symm
      cases h : d.ths[i] with
      | mk p r b => simp_all [t]
    simp only [c,eq,List.set_getElem_self]
    have : x.mem = d.mem := hm.trans rel.mem.symm
    simp [this]
  · right
    refine ⟨i,by simpa [c] using hc,d.ths[i],d.mem,?_,?_⟩
    have decomp : Th.mk d.ths[i].prog u.regs u.buf = d.ths[i] := by
      rw [← hu.1,← hu.2]
    · have hm : d.mem = n := rel.mem
      rw [decomp,← hm] at event
      simpa only [c,t,List.getElem_set_self] using event
    · simp only [c,List.set_set,List.set_getElem_self]

/-- Every finite runtime-PC execution, including any number of back edges,
replays as one existing TSO execution of its synthesized per-CPU dynamic paths.
Any selected endpoint suffix may be retained. This is not a static CFG/SC
reduction or an a priori finite unrolling assumption. -/
theorem Run.project {x y} (run : Run x y) {d} (rel : DataMatch d y) :
    ∃ c, DataMatch c x ∧ Reach c d := by
  induction run generalizing d with
  | refl => exact ⟨d,rel,.refl _⟩
  | step act _ ih =>
    obtain ⟨mid,matchMid,tail⟩ := ih rel
    obtain ⟨c,matchStart,event⟩ := step_project act matchMid
    rcases event with rfl | event
    · exact ⟨_,matchStart,tail⟩
    · exact ⟨_,matchStart,.step event tail⟩

/-- A semantic code discipline, independent of any bound on the number of
loop iterations. It admits Boolean loads/stores, constants and fences. -/
def booleanOp : TOp → Prop
  | .basic (.li _ n) => n ≤ 1
  | .basic (.ld ..) | .basic (.st ..) | .basic .fence | .mfence => True
  | _ => False

def BooleanCode (u : Cpu) : Prop :=
  ∀ o, Instr.effect o ∈ u.image → booleanOp o

def Bounded (r : Nat → Nat) : Prop := ∀ a, r a ≤ 1
def QueueBounded (b : List (Nat × Nat)) : Prop := ∀ w ∈ b, w.2 ≤ 1

def Inv (x : Machine) : Prop := Bounded x.mem ∧
  ∀ u ∈ x.cpus, BooleanCode u ∧ Bounded u.regs ∧ QueueBounded u.buf

private theorem update_bound {r a v} (h : Bounded r) (hv : v ≤ 1) : Bounded (upd r a v) := by
  intro i
  by_cases e : i = a <;> simp [upd,e,h i,hv]

private theorem forward_bound {b m a} (hb : QueueBounded b) (hm : Bounded m) :
    readB b m a ≤ 1 := by
  have fold : ∀ (xs : List (Nat × Nat)) (acc : Option Nat), QueueBounded xs →
      (∀ v, acc = some v → v ≤ 1) →
      ∀ v, xs.foldl (fun acc w => if w.1 = a then some w.2 else acc) acc = some v → v ≤ 1 := by
    intro xs
    induction xs with
    | nil => intro acc _ h; exact h
    | cons w ws ih =>
      intro acc h ha
      apply ih
      · intro v hv; exact h v (by simp [hv])
      · intro v hv
        dsimp only at hv
        split at hv
        · cases hv; exact h w (by simp)
        · exact ha v hv
  have h := fold b none hb (by simp)
  unfold readB
  cases e : b.foldl (fun acc w => if w.1 = a then some w.2 else acc) none with
  | none => simpa [e] using hm a
  | some v => simpa [e] using h v e

private theorem effect_bound {o r b m r' b' n} (op : booleanOp o)
    (hr : Bounded r) (hb : QueueBounded b) (hm : Bounded m)
    (act : exec1 o r b m = some (r',b',n)) :
    Bounded r' ∧ QueueBounded b' ∧ Bounded n := by
  cases o with
  | basic o =>
    cases o with
    | li d v =>
      cases act
      exact ⟨update_bound hr op,hb,hm⟩
    | ld d a =>
      cases act
      exact ⟨update_bound hr (forward_bound hb hm),hb,hm⟩
    | st a s =>
      cases act
      refine ⟨hr,?_,hm⟩
      intro w hw
      rcases List.mem_append.mp hw with hw | hw
      · exact hb w hw
      · obtain rfl := List.mem_singleton.mp hw; exact hr s
    | fence =>
      cases b with
      | nil => cases act; exact ⟨hr,hb,hm⟩
      | cons => contradiction
    | _ => contradiction
  | mfence =>
    cases b with
    | nil => cases act; exact ⟨hr,hb,hm⟩
    | cons => contradiction
  | _ => contradiction

/-- The Boolean-state invariant persists through arbitrary runtime back edges
and arbitrary interleaved flushes, without a terminating enumeration. -/
theorem Local.invariant {u m v n} (h : Local u m v n)
    (code : BooleanCode u) (hr : Bounded u.regs) (hb : QueueBounded u.buf)
    (hm : Bounded m) : BooleanCode v ∧ Bounded v.regs ∧ QueueBounded v.buf ∧ Bounded n := by
  cases h with
  | effect atPC act =>
    have op := code _ (List.mem_of_getElem? atPC)
    obtain ⟨hr,hb,hm⟩ := effect_bound op hr hb hm act
    exact ⟨code,hr,hb,hm⟩
  | branch => exact ⟨code,hr,hb,hm⟩
  | jump => exact ⟨code,hr,hb,hm⟩
  | @flush p pc r a v b m =>
    exact ⟨code,hr,(fun w hw => hb w (by simp [hw])),update_bound hm (hb (a,v) (by simp))⟩

theorem step_invariant {x y} (act : Step x y) (h : Inv x) : Inv y := by
  obtain ⟨i,hi,u,n,act,rfl⟩ := act
  obtain ⟨code,hr,hb⟩ := h.2 _ (List.getElem_mem hi)
  obtain ⟨code,hr,hb,hm⟩ := act.invariant code hr hb h.1
  refine ⟨hm,?_⟩
  intro v hv
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hv
  simp only [List.length_set] at hj
  by_cases e : i = j
  · subst j; simpa [hj] using And.intro code (And.intro hr hb)
  · simpa [List.getElem_set_ne e] using h.2 x.cpus[j] (List.getElem_mem hj)

theorem run_invariant {x y} (run : Run x y) (h : Inv x) : Inv y := by
  induction run with
  | refl => exact h
  | step act _ ih => exact ih (step_invariant act h)

/-- Immutable static images survive every iteration and competitor step. -/
theorem step_images {x y} (act : Step x y) :
    y.cpus.map Cpu.image = x.cpus.map Cpu.image := by
  obtain ⟨i,hi,u,n,act,rfl⟩ := act
  apply List.ext_getElem
  · simp
  · intro j hj hk
    simp only [List.length_map,List.length_set] at hj hk
    simp only [List.getElem_map]
    by_cases e : i = j
    · subst j; simpa [hj] using act.image
    · simp [List.getElem_set_ne e]

theorem run_images {x y} (run : Run x y) :
    y.cpus.map Cpu.image = x.cpus.map Cpu.image := by
  induction run with
  | refl => rfl
  | step act _ ih => exact ih.trans (step_images act)

end FormLang.Sys.Tso.Control
