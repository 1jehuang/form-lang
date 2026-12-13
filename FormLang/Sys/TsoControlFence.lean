import FormLang.Sys.TsoControl

/-! Forward may-pending analysis and automatic MFENCE placement for immutable
`Control` images. Both branch arms participate, including back edges. No
alias assumptions, fairness, or bound on dynamic execution. The objective is
an empty local FIFO at every ordinary load, not minimality or SC equivalence. -/
namespace FormLang.Sys.Tso.Control.Fence

abbrev Mask := Nat → Bool

def transfer (d : Bool) : TOp → Bool
  | .basic (.st ..) => true
  | .basic .fence | .mfence | .xchg .. | .xadd .. | .cmpxchg .. => false
  | _ => d

def edges (d : Bool) (i : Nat) : Instr → List Nat
  | .effect o => if transfer d o then [i+1] else []
  | .jump t => if d then [t] else []
  | .branchZero _ t => if d then [t,i+1] else []

def Flow (p : List Instr) (d : Mask) : Prop :=
  ∀ i a, p[i]? = some a → ∀ j ∈ edges (d i) i a, d j = true

private def propagate (p : List Instr) (d : Mask) : List Nat :=
  (List.range p.length).flatMap fun i =>
    match p[i]? with
    | some a => edges (d i) i a
    | none => []

private def solve (p : List Instr) : Nat → List Nat → List Nat
  | 0, s => s
  | n+1, s =>
    let next := propagate p s.contains
    if next.all s.contains then s else solve p n next

/-- The iteration budget controls precision only. Independently check closure
before trusting a candidate, otherwise conservatively mark every PC. -/
def dirty (p : List Instr) : Mask :=
  let d := (solve p (p.length+1) []).contains
  if (propagate p d).all d then d else fun _ => true

theorem dirty_flow (p : List Instr) : Flow p (dirty p) := by
  unfold dirty
  dsimp only
  split
  · rename_i ok
    intro i a h j hj
    apply List.all_eq_true.mp ok
    apply List.mem_flatMap.mpr
    refine ⟨i,List.mem_range.mpr (List.getElem?_eq_some_iff.mp h).choose,?_⟩
    simpa [h] using hj
  · intro _ _ _ _ _; rfl

private theorem transfer_sound {o r b m r' b' n d}
    (e : exec1 o r b m = some (r',b',n)) (h : b ≠ [] → d = true)
    (ne : b' ≠ []) : transfer d o = true := by
  cases o with
  | basic a =>
    cases a with
    | fence => cases b <;> cases e; contradiction
    | st => rfl
    | ldw | stw => cases e
    | _ => cases e; exact h ne
  | _ => cases b <;> cases e; contradiction

private def Holds (d : Mask) (u : Cpu) : Prop :=
  Flow u.image d → u.buf ≠ [] → d u.pc = true

private theorem local_holds {u m v n d} (act : Local u m v n) (h : Holds d u) : Holds d v := by
  intro flow ne
  rw [act.image] at flow
  specialize h flow
  cases act with
  | effect atPC e =>
    apply flow _ _ atPC
    simp [edges,transfer_sound e h ne]
  | branch atPC =>
    apply flow _ _ atPC
    simp only [edges,h ne,ite_true]
    split <;> simp
  | jump atPC =>
    apply flow _ _ atPC
    simp [edges,h ne]
  | flush => exact h (by simp)

private theorem run_holds {x y d} (run : Run x y) (h : ∀ u ∈ x.cpus, Holds d u) :
    ∀ v ∈ y.cpus, Holds d v := by
  induction run with
  | refl => exact h
  | @step x y z act _ ih =>
    apply ih
    obtain ⟨i,hi,u,n,act,rfl⟩ := act
    intro v hv
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hv
    simp only [List.length_set] at hj
    by_cases e : i = j
    · subst j; simpa [hj] using local_holds act (h _ (List.getElem_mem hi))
    · simpa [List.getElem_set_ne e] using h x.cpus[j] (List.getElem_mem hj)

/-- Sound at every finite prefix, even for untransformed code. -/
theorem pending {x y} (run : Run x y) (empty : ∀ u ∈ x.cpus, u.buf = [])
    {v} (hv : v ∈ y.cpus) (ne : v.buf ≠ []) : dirty v.image v.pc = true :=
  run_holds run (fun u hu _ h => False.elim (h (empty u hu))) v hv (dirty_flow _) ne

private def isLoad : Instr → Bool
  | .effect (.basic (.ld ..)) => true
  | _ => false

/-- A set of conservative insertion sites indexed by original PC. -/
def site (p : List Instr) : Mask :=
  let d := dirty p
  fun i => d i && (p[i]?.map isLoad).getD false

def relocate : Instr → Instr
  | .effect o => .effect o
  | .branchZero r t => .branchZero r (2*t)
  | .jump t => .jump (2*t)

/-- Two slots per source PC. Both incoming branch targets and fallthroughs
enter the guard. A skip jumps to the payload without changing registers. -/
def place (p : List Instr) : List Instr :=
  let marked := site p
  List.ofFn fun k : Fin (2*p.length) =>
    let i := k.val / 2
    if k.val % 2 = 0 then
      if marked i then .effect .mfence else .jump (k.val+1)
    else relocate (p.get ⟨i, by dsimp [i]; omega⟩)

private def lifted (p : List Instr) (k : Nat) : Bool :=
  let i := k / 2
  if k % 2 = 0 then dirty p i else dirty p i && !site p i

@[simp] private theorem even (p i) : lifted p (2*i) = dirty p i := by simp [lifted]
@[simp] private theorem odd (p i) : lifted p (2*i+1) = (dirty p i && !site p i) := by
  have h : (2*i+1)/2 = i := by omega
  simp [lifted,h,Nat.add_mod]

theorem guard (p : List Instr) (i) (h : i < p.length) : (place p)[2*i]? =
    some (if site p i then .effect .mfence else .jump (2*i+1)) := by
  simp [place,show 2*i < 2*p.length by omega]

theorem payload (p : List Instr) (i) (h : i < p.length) :
    (place p)[2*i+1]? = some (relocate p[i]) := by
  simp [place,show 2*i+1 < 2*p.length by omega,
    show (2*i+1)/2 = i by omega,Nat.add_mod]

/-- Every actual pending ordinary load of the original program gets a guard. -/
theorem pending_guard {x y} (run : Run x y) (empty : ∀ u ∈ x.cpus, u.buf = [])
    {v} (hv : v ∈ y.cpus) (ne : v.buf ≠ []) {r a}
    (load : v.image[v.pc]? = some (.effect (.basic (.ld r a)))) :
    (place v.image)[2*v.pc]? = some (.effect .mfence) := by
  rw [guard _ _ (List.getElem?_eq_some_iff.mp load).choose]
  simp [site,pending run empty hv ne,load,isLoad]

private theorem transfer_mono (o : TOp) (d b : Bool) :
    transfer (d && b) o = true → transfer d o = true := by
  cases o with
  | basic a => cases a <;> simp [transfer] <;> exact fun h _ => h
  | _ => simp [transfer]

private theorem payload_edges (p : List Instr) (i) (h : i < p.length) (j) :
    j ∈ edges (lifted p (2*i+1)) (2*i+1) (relocate p[i]) → lifted p j = true := by
  have flow := dirty_flow p i _ (List.getElem?_eq_getElem h)
  rw [odd]
  have next : 2*i+1+1 = 2*(i+1) := by omega
  cases e : p[i] with
  | effect o =>
    simp only [relocate,edges,next]
    split
    · rename_i yes
      intro hj
      obtain rfl := List.mem_singleton.mp hj
      rw [even]
      apply flow
      simp [e,edges,transfer_mono _ _ _ yes]
    · simp
  | jump t =>
    cases hd : dirty p i <;> cases site p i <;>
      simp [e,relocate,edges,hd] at flow ⊢
    rintro rfl; exact (even p t).trans flow
  | branchZero r t =>
    cases hd : dirty p i <;> cases site p i <;>
      simp [e,relocate,edges,hd,next] at flow ⊢
    rintro (rfl | rfl) <;> simp [flow]

theorem slots {p : List Instr} {k a} (h : (place p)[k]? = some a) :
    ∃ i, ∃ hi : i < p.length,
      (k = 2*i ∧ a = (if site p i then .effect .mfence else .jump (2*i+1))) ∨
      (k = 2*i+1 ∧ a = relocate p[i]) := by
  have hk := (List.getElem?_eq_some_iff.mp h).choose
  simp [place] at hk
  have hi : k/2 < p.length := by omega
  refine ⟨k/2,hi,?_⟩
  rcases show k = 2*(k/2) ∨ k = 2*(k/2)+1 by omega with he | he
  · rw [he] at h
    exact .inl ⟨he,Option.some.inj (h.symm.trans (guard p _ hi))⟩
  · rw [he] at h
    exact .inr ⟨he,Option.some.inj (h.symm.trans (payload p _ hi))⟩

private theorem place_flow (p : List Instr) : Flow (place p) (lifted p) := by
  intro k a h j
  obtain ⟨i,hi,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ := slots h
  · cases hs : site p i <;> cases hd : dirty p i <;> simp [hd,edges,transfer]
    rintro rfl; simp [hs,hd]
  · exact payload_edges p i hi j

private theorem unmarked {p : List Instr} {k r a}
    (h : (place p)[k]? = some (.effect (.basic (.ld r a)))) : lifted p k = false := by
  obtain ⟨i,hi,⟨rfl,e⟩ | ⟨rfl,e⟩⟩ := slots h
  · split at e <;> cases e
  · cases he : p[i] with
    | effect o =>
      rw [he,relocate] at e
      cases e
      simp [site,List.getElem?_eq_getElem hi,he,isLoad]
    | _ => simp [he,relocate] at e

/-- In any machine with initially empty queues, every CPU running a placed
image has a drained FIFO whenever it faces a load. Other CPUs need not be
transformed. This covers arbitrary PC revisits and flush schedules. -/
theorem place_safe {x y} (run : Run x y) (empty : ∀ u ∈ x.cpus, u.buf = [])
    {v} (hv : v ∈ y.cpus) {p} (image : v.image = place p) {r a}
    (load : v.image[v.pc]? = some (.effect (.basic (.ld r a)))) : v.buf = [] := by
  rw [image] at load
  apply Decidable.byContradiction
  intro ne
  have flow : Flow v.image (lifted p) := image.symm ▸ place_flow p
  have yes := run_holds run (fun u hu _ h => False.elim (h (empty u hu))) v hv flow ne
  simp [unmarked load] at yes

/-- Runs interleaved with environment steps that may rewrite any shared memory
cell, including cells the placed code reads, but no CPU state. -/
inductive EnvRun : Machine → Machine → Prop where
  | refl (x) : EnvRun x x
  | step {x y z} : Step x y → EnvRun y z → EnvRun x z
  | env {x y z} : y.cpus = x.cpus → EnvRun y z → EnvRun x z

theorem EnvRun.images {x y} (run : EnvRun x y) :
    y.cpus.map Cpu.image = x.cpus.map Cpu.image := by
  induction run with
  | refl => rfl
  | step h _ ih => exact ih.trans (run_images (.step h (.refl _)))
  | env h _ ih => exact ih.trans (by rw [h])

private theorem env_holds {x y d} (run : EnvRun x y) (h : ∀ u ∈ x.cpus, Holds d u) :
    ∀ v ∈ y.cpus, Holds d v := by
  induction run with
  | refl => exact h
  | step act _ ih => exact ih (run_holds (.step act (.refl _)) h)
  | env eq _ ih => exact ih (eq ▸ h)

/-- `place_safe` under arbitrary foreign memory writes between steps. The
analysis never consults memory values, so foreign writes cannot fill a FIFO. -/
theorem place_safe_env {x y} (run : EnvRun x y) (empty : ∀ u ∈ x.cpus, u.buf = [])
    {v} (hv : v ∈ y.cpus) {p} (image : v.image = place p) {r a}
    (load : v.image[v.pc]? = some (.effect (.basic (.ld r a)))) : v.buf = [] := by
  rw [image] at load
  apply Decidable.byContradiction
  intro ne
  have flow : Flow v.image (lifted p) := image.symm ▸ place_flow p
  have yes := env_holds run (fun u hu _ h => False.elim (h (empty u hu))) v hv flow ne
  simp [unmarked load] at yes

end FormLang.Sys.Tso.Control.Fence
