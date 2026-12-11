import Std

/-!
# Experiment (G14): the device as a memory observer

A single CPU publishes a DMA descriptor and rings a UC doorbell. The device,
on each doorbell write `(reg, p)`, reads the descriptor at address `p` from its
own view of memory (`dram`). Memory types (Intel SDM vol. 3 ch. 11, vol. 2
SFENCE/CLFLUSH, vol. 3 §9.2):

* `wb`: write-back, device-coherent (snooped DMA). A drained store is seen.
* `wbNc`: write-back with non-snooping DMA. Drained stores sit in a dirty
  cache line the device cannot see until CLFLUSH writes it back.
* `wc`: write-combining. WC stores bypass the FIFO store buffer and drain in
  any order. A UC write is not assumed to drain them first (the SDM lists it
  as a WC-buffer eviction event but not as an ordering guarantee), so that
  behaviour is left open.
* `uc`: the doorbell register.

The store buffer is FIFO for WB/UC stores and CLFLUSH (CLFLUSH is ordered
with respect to writes). SFENCE retires only once all earlier WC stores are
visible. Not modelled: CLFLUSHOPT/CLWB, MFENCE, loads, multiple CPUs, IOMMU.

`traces n s` enumerates every complete device trace; `run_mem`/`mem_run` show
it is exactly the set of `Run`s, so `decide` over it proves facts about *all*
allowed executions:

* `wb_publish`: WB store then doorbell: the device always sees the descriptor.
* `wc_needs_sfence` / `wc_sfence_publish`: without SFENCE some run shows stale
  data; with it, none does.
* `nc_needs_clflush` / `nc_sfence_insufficient` / `nc_clflush_publish`:
  non-coherent DMA always sees stale data, SFENCE does not help, CLFLUSH does.

Not imported by production modules. Build with
`lake env lean FormLang/Experiments/X86DeviceObserver.lean`.
-/

namespace FormLang.Experiments.X86DeviceObserver

inductive Kind | wb | wbNc | wc | uc
  deriving DecidableEq, Repr

inductive Instr
  | st (k : Kind) (a v : Nat)
  | sfence
  | clflush (a : Nat)
  deriving DecidableEq, Repr

/-- The device received doorbell value `p` on register `reg` and read `seen`
at descriptor address `p`. -/
inductive Event | doorbell (reg p seen : Nat)
  deriving DecidableEq, Repr

abbrev Mem := List (Nat × Nat)   -- newest first; absent addresses read 0

def look (m : Mem) (a : Nat) : Nat := ((m.find? (·.1 == a)).map (·.2)).getD 0

structure State where
  prog : List Instr
  sb : List Instr := []        -- FIFO store buffer
  wc : Mem := []               -- WC buffer, unordered
  cache : Mem := []            -- dirty lines invisible to non-snooping DMA
  dram : Mem := []             -- device view

/-- Retire the store-buffer head. -/
def retire : Instr → State → Option Event × State
  | .st .uc r p, s => (some (.doorbell r p (look s.dram p)), s)
  | .st .wbNc a v, s => (none, {s with cache := (a, v) :: s.cache})
  | .st _ a v, s => (none, {s with dram := (a, v) :: s.dram})
  | .clflush a, s => (none,
      match s.cache.find? (·.1 == a) with
      | some (_, v) => {s with dram := (a, v) :: s.dram, cache := s.cache.filter (·.1 != a)}
      | none => s)
  | .sfence, s => (none, s)

def issue (s : State) : List (Option Event × State) :=
  match s.prog with
  | [] => []
  | i :: p =>
    match i with
    | .st .wc a v => [(none, {s with prog := p, wc := s.wc ++ [(a, v)]})]
    | .sfence => if s.wc.isEmpty then [(none, {s with prog := p})] else []
    | _ => [(none, {s with prog := p, sb := s.sb ++ [i]})]

def drainSb (s : State) : List (Option Event × State) :=
  match s.sb with
  | [] => []
  | i :: rest => [retire i {s with sb := rest}]

/-- Each element with the rest of the list. -/
def picks {α} : List α → List (α × List α)
  | [] => []
  | x :: xs => (x, xs) :: (picks xs).map fun p => (p.1, x :: p.2)

theorem picks_length {α} : ∀ (l : List α) p, p ∈ picks l → p.2.length + 1 = l.length
  | [], _, h => by simp [picks] at h
  | x :: xs, p, h => by
    simp only [picks, List.mem_cons, List.mem_map] at h
    rcases h with rfl | ⟨q, hq, rfl⟩
    · rfl
    · simp [picks_length xs q hq]

def drainWc (s : State) : List (Option Event × State) :=
  (picks s.wc).map fun p => (none, {s with wc := p.2, dram := p.1 :: s.dram})

/-- All successor steps. -/
def next (s : State) : List (Option Event × State) := issue s ++ drainSb s ++ drainWc s

def done (s : State) : Bool := s.prog.isEmpty && s.sb.isEmpty && s.wc.isEmpty

/-- Complete executions and their device traces. -/
inductive Run : State → List Event → Prop
  | done {s} : done s = true → Run s []
  | step {s e t tr} : (e, t) ∈ next s → Run t tr → Run s (e.toList ++ tr)

def traces : Nat → State → List (List Event)
  | 0, s => if done s then [[]] else []
  | n + 1, s => if done s then [[]] else
      (next s).flatMap fun p => (traces n p.2).map (p.1.toList ++ ·)

def size (s : State) : Nat := 2 * s.prog.length + s.sb.length + s.wc.length

theorem retire_frame (i : Instr) (s : State) :
    (retire i s).2.prog = s.prog ∧ (retire i s).2.sb = s.sb ∧ (retire i s).2.wc = s.wc := by
  unfold retire
  split <;> (try split) <;> simp

theorem next_size {s : State} {p} (h : p ∈ next s) : size p.2 < size s := by
  simp only [next, List.mem_append] at h
  rcases h with (h | h) | h
  · unfold issue at h
    split at h
    · simp at h
    · rename_i i ps hp
      split at h
      · simp at h; subst h; simp [size, hp]; omega
      · split at h <;> simp at h; subst h; simp [size, hp]
      · simp at h; subst h; simp [size, hp]; omega
  · unfold drainSb at h
    split at h
    · simp at h
    · rename_i i rest hs
      simp at h; subst h
      obtain ⟨h1, h2, h3⟩ := retire_frame i {s with sb := rest}
      simp only [size, h1, h2, h3, hs, List.length_cons]; omega
  · simp only [drainWc, List.mem_map] at h
    obtain ⟨q, hq, rfl⟩ := h
    have := picks_length _ _ hq
    simp only [size]; omega

theorem next_done {s : State} (h : done s = true) : next s = [] := by
  simp only [done, Bool.and_eq_true, List.isEmpty_iff] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  simp [next, issue, drainSb, drainWc, picks, h1, h2, h3]

/-- Every run is enumerated. -/
theorem run_mem {s tr} (h : Run s tr) : ∀ n, size s ≤ n → tr ∈ traces n s := by
  induction h with
  | done hd => intro n _; cases n <;> simp [traces, hd]
  | @step s e t tr hn _ ih =>
    intro n hle
    have hlt := next_size hn
    have hnd : done s = false := by
      cases hd : done s
      · rfl
      · simp [next_done hd] at hn
    cases n with
    | zero => simp at hlt; omega
    | succ n =>
      simp only [traces, hnd, Bool.false_eq_true, ite_false, List.mem_flatMap, List.mem_map]
      exact ⟨(e, t), hn, tr, ih n (by simp at hlt; omega), rfl⟩

/-- Every enumerated trace is a run. -/
theorem mem_run : ∀ n s tr, tr ∈ traces n s → Run s tr
  | 0, s, tr, h => by
    simp only [traces] at h
    split at h <;> simp at h; subst h; exact .done (by assumption)
  | n + 1, s, tr, h => by
    simp only [traces] at h
    split at h
    · simp at h; subst h; exact .done (by assumption)
    · simp only [List.mem_flatMap, List.mem_map] at h
      obtain ⟨⟨e, t⟩, hp, tr', ht, rfl⟩ := h
      exact .step hp (mem_run n t tr' ht)

theorem runs_eq (s : State) (tr : List Event) : Run s tr ↔ tr ∈ traces (size s) s :=
  ⟨fun h => run_mem h _ (Nat.le_refl _), mem_run _ _ _⟩

/-! ## Descriptor publish litmus tests

Descriptor at address 100 gets value 7, doorbell register 0xF00 gets the
descriptor address. -/

def desc : Nat := 100
def bell : Nat := 0xF00
def ok : List Event := [.doorbell bell desc 7]
def stale : List Event := [.doorbell bell desc 0]

def wbProg := [Instr.st .wb desc 7, .st .uc bell desc]
def wcProg := [Instr.st .wc desc 7, .st .uc bell desc]
def wcFence := [Instr.st .wc desc 7, .sfence, .st .uc bell desc]
def ncProg := [Instr.st .wbNc desc 7, .st .uc bell desc]
def ncFence := [Instr.st .wbNc desc 7, .sfence, .st .uc bell desc]
def ncFlush := [Instr.st .wbNc desc 7, .clflush desc, .st .uc bell desc]

theorem wb_publish : ∀ tr, Run ⟨wbProg, [], [], [], []⟩ tr → tr = ok := by
  intro tr h; rw [runs_eq] at h; revert tr h; decide +kernel

theorem wc_needs_sfence : Run ⟨wcProg, [], [], [], []⟩ stale := by
  rw [runs_eq]; decide +kernel

theorem wc_sfence_publish : ∀ tr, Run ⟨wcFence, [], [], [], []⟩ tr → tr = ok := by
  intro tr h; rw [runs_eq] at h; revert tr h; decide +kernel

theorem nc_needs_clflush : ∀ tr, Run ⟨ncProg, [], [], [], []⟩ tr → tr = stale := by
  intro tr h; rw [runs_eq] at h; revert tr h; decide +kernel

theorem nc_sfence_insufficient : ∀ tr, Run ⟨ncFence, [], [], [], []⟩ tr → tr = stale := by
  intro tr h; rw [runs_eq] at h; revert tr h; decide +kernel

theorem nc_clflush_publish : ∀ tr, Run ⟨ncFlush, [], [], [], []⟩ tr → tr = ok := by
  intro tr h; rw [runs_eq] at h; revert tr h; decide +kernel

/-- Every program above has at least one complete run (no deadlock). -/
theorem all_progress : [wbProg, wcProg, wcFence, ncProg, ncFence, ncFlush].all
    (fun p => !(traces (size ⟨p, [], [], [], []⟩) ⟨p, [], [], [], []⟩).isEmpty) = true := by
  decide +kernel

end FormLang.Experiments.X86DeviceObserver
