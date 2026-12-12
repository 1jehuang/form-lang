import FormLang.Sys.TsoSpin

/-!
# Linked BIOS `SpinLock<PipeBuf>::lock` to Spin and x86-TSO

`scripts/check-tso-retry.py` rebuilds the sibling kernel and submits the raw
symbol prefix and addresses to `accept`. Exact basic-block decoder for this
one layout, not arbitrary x86. Offsets relative to the symbol. Stop at +22
(success continuation, including cost accounting, outside this contract).

Assume ordinary instruction semantics, no faults or code changes, valid stack,
RDI + 80 denotes the isolated WB lock byte X, RBX copies RDI. The call to
service_pending, if it returns, preserves RBX/R14/RBP and has no projected
accesses. Stack, PAUSE, unrelated traffic and local computation erase under
TsoSpin's assumptions. No progress or hook termination claim. The low byte
of wrapping EBP suffices for TEST BPL. XOR resets AL on **each** attempt:
the linear TSO projection has distinct constant-zero input and old-value
output registers, not a loop-carried expected value. Supplied TSO programs
are finite dynamic paths, not static machine programs. Other CPUs obey Spin.
-/

namespace FormLang.Sys.Tso.Retry
open Spin Isa

abbrev Bytes := List Nat

-- push rbp,r14,rbx; mov rbx,rdi; xor ebp,ebp; mov r14b,1;
-- xor eax,eax; lock cmpxchg [rdi+80],r14b; jne +56 (symbol-relative target)
def entry : Bytes := [0x55,0x41,0x56,0x53,0x48,0x89,0xfb,0x31,0xed,0x41,0xb6,1,
  0x31,0xc0,0xf0,0x44,0x0f,0xb0,0x77,80,0x75,0x22]

-- +56: xor ebp,ebp; jmp +74; padding
-- +64: xor eax,eax; lock cmpxchg [rbx+80],r14b; je +22
-- +74: pause; inc ebp; test bpl,bpl; jne +64; call rel32
def loopBody : Bytes := [0x31,0xed,0xeb,14,0x0f,0x1f,0x40,0,
  0x31,0xc0,0xf0,0x44,0x0f,0xb0,0x73,80,0x74,0xcc,
  0xf3,0x90,0xff,0xc5,0x40,0x84,0xed,0x75,0xed,0xe8]

-- +88: jmp +64 after hook returns
def back : Bytes := [0xeb,0xe6]

def blocks (b : Bytes) := (b.take 22, (b.drop 56).take 28, (b.drop 88).take 2)

def signed (width n : Nat) : Int := if n < width / 2 then n else (n : Int) - width

def accept (base hook : Nat) (b : Bytes) : Bool :=
  let d := (b[84]?.getD 0) + 256 * ((b[85]?.getD 0) + 256 * ((b[86]?.getD 0) + 256 * (b[87]?.getD 0)))
  decide (b.length = 90 ∧ blocks b = (entry, loopBody, back) ∧ b.all (fun x => decide (x < 256)) = true ∧
    (base : Int) + 88 + signed (2^32) d = hook)

/-- One macrostep from entry or the retry header, through any failure path
(including a returning hook). Compute targets from the encoded rel8s. -/
structure Edge where
  dst : Int
  counter : Nat
  service : Bool
  deriving DecidableEq

def flow (code : Bytes × Bytes × Bytes) (first : Bool) (count old : Nat) : Edge :=
  let (a, l, j) := code
  let zf := old == 0
  let pc : Int := if first then (if zf then 22 else 22 + signed 256 a[21]!)
            else (if zf then 74 + signed 256 l[17]! else 74)
  let pausePc := if pc == 56 then 60 + signed 256 l[3]! else pc
  let n := if first || pc == 56 then 0 else count
  if pausePc != 74 then ⟨pausePc, n, false⟩ else
    let k := (n + 1) % 256
    if k == 0 then ⟨90 + signed 256 j[1]!, k, true⟩
    else ⟨83 + signed 256 l[26]!, k, false⟩

def inc (first : Bool) (count : Nat) := ((if first then 0 else count) + 1) % 256

theorem edges {base hook b} (h : accept base hook b) (first : Bool) (count old : Nat) :
    flow (blocks b) first count old =
      if old = 0 then ⟨22, if first then 0 else count, false⟩
      else ⟨64, inc first count, inc first count == 0⟩ := by
  rw [(of_decide_eq_true h).2.1]
  cases first <;> by_cases hz : old = 0 <;>
    simp [flow, entry, loopBody, back, signed, hz, inc] <;> split <;> simp_all

/-- Register renaming for the memory projection: old, lock, zero, one. -/
def attempt : TOp := .cmpxchg 4 1 7 3

/-- Empty FIFO at retirement. The suffix can contain further attempts or
ordinary critical-section operations. -/
structure Ready (i : Nat) (s : State) (p : List TOp) (r : Mem) : Prop where
  valid : i < s.hw.ths.length
  thread : s.hw.ths[i]'valid = ⟨attempt :: p, r, []⟩
  outside : s.pc i ≠ .held
  addr : r 1 = X
  zero : r 7 = 0
  one : r 3 = 1

/-- Hardware effect plus an observer that marks permission on the *branch*
to the success continuation. No Spin transition assumed here. -/
def retire (i : Nat) (s : State) (p : List TOp) (r : Mem) (e : Edge) : State :=
  let old := s.hw.mem X
  advance s i ⟨p, upd r 4 old, []⟩ (if old = 0 then upd s.hw.mem X 1 else s.hw.mem)
    (if e.dst = 22 then .held else s.pc i) s.value

def edge (b : Bytes) (first : Bool) (n : Nat) (s : State) := flow (blocks b) first n (s.hw.mem X)

theorem retire_move {base hook b i s p r} (h : accept base hook b) (a : Ready i s p r)
    (first n) : Move s (retire i s p r (edge b first n s)) := by
  unfold retire edge
  rw [edges h]
  apply Move.cpu a.valid
  rw [a.thread]
  have act : Act ⟨attempt :: p,r,[]⟩ s.hw.mem (s.pc i) s.value _ _ _ _ :=
    .cas a.outside a.addr a.zero a.one
  split <;> simp_all

/-- Only other CPUs can step between this CPU's attempts. -/
inductive Env (i : Nat) : State → State → Prop where
  | refl (s) : Env i s s
  | step {s : State} {j t m q v u} (ne : j ≠ i) (hj : j < s.hw.ths.length)
      (a : Act s.hw.ths[j] s.hw.mem (s.pc j) s.value t m q v) :
      Env i (advance s j t m q v) u → Env i s u

theorem Env.project {i s t} (h : Env i s t) : Run s t ∧ t.pc i = s.pc i := by
  induction h with
  | refl => exact ⟨.refl _, rfl⟩
  | step ne hj a _ ih => exact ⟨.step (.cpu hj a) ih.1, ih.2.trans (by simp [advance, ne])⟩

/-- Finite prefixes including arbitrarily many failed attempts.
The final Bool says whether execution reached +22, not whether Rust returned. -/
inductive Trace (b : Bytes) (i : Nat) : Bool → Nat → State → List Bool → Bool → State → Prop where
  | stop {f n s} : Trace b i f n s [] false s
  | exit {f n s p r} : Ready i s p r → (edge b f n s).dst = 22 →
      Trace b i f n s [] true (retire i s p r (edge b f n s))
  | retry {f n s p r u log done t} : Ready i s p r → (edge b f n s).dst = 64 →
      Env i (retire i s p r (edge b f n s)) u →
      Trace b i false (edge b f n s).counter u log done t →
      Trace b i f n s ((edge b f n s).service :: log) done t

private theorem join {s t u} (a : Run s t) (b : Run t u) : Run s u := by
  induction a with
  | refl => exact b
  | step m _ ih => exact .step m (ih b)

theorem projects {base hook b i f n s log done t} (h : accept base hook b)
    (tr : Trace b i f n s log done t) :
    Run s t ∧ t.pc i = if done then .held else s.pc i := by
  induction tr with
  | stop => exact ⟨.refl _, rfl⟩
  | exit a dst => exact ⟨.step (retire_move h a _ _) (.refl _), by simp [retire, advance, dst]⟩
  | retry a dst env _ ih =>
    obtain ⟨run, same⟩ := env.project
    refine ⟨.step (retire_move h a _ _) (join run ih.1), ?_⟩
    rw [ih.2, same]
    simp [retire, advance, dst]

theorem retry_safe {base hook b i s log done t ps m} (h : accept base hook b)
    (pre : Run (start ps m) s) (tr : Trace b i true 0 s log done t) :
    Reach s.hw t.hw ∧ Inv t ∧ t.pc i = (if done then .held else s.pc i) ∧
    (done = true → (∀ j, t.pc j = .held → i = j) ∧ readB (buf t.hw i) t.hw.mem Y = t.value) := by
  obtain ⟨run, pc⟩ := projects h tr
  obtain ⟨_, inv, mutex, pub⟩ := spinlock_plan (join pre run)
  refine ⟨run.reach, inv, pc, fun d => ?_⟩
  have held : t.pc i = .held := by simp [pc, d]
  exact ⟨fun j => mutex i j held, pub i held⟩

/-- Exactly one hook dispatch per 256 failed attempts, including across
counter wrap. The log has one entry per failure, none on success. -/
def cadence (n : Nat) : List Bool → Prop
  | [] => True
  | x :: xs => x = ((n + 1) % 256 == 0) ∧ cadence ((n + 1) % 256) xs

theorem service_cadence {base hook b i f n s log done t} (h : accept base hook b)
    (tr : Trace b i f n s log done t) : cadence (if f then 0 else n) log := by
  induction tr with
  | stop | exit => trivial
  | @retry f n s p r u log done t a dst env tr ih =>
    unfold edge at dst ih ⊢
    rw [edges h] at dst ih ⊢
    split at dst <;> simp_all [cadence, inc]

/-- Non-vacuity for every accepted build: CPU 0 publishes one and releases,
CPU 1 fails while that release is pending, then retries after both flushes. -/
def race := start [([attempt, stY, .basic (.st 1 7)], r0),
  ([attempt, attempt], r0)] (fun _ => 0)

private theorem before {s t : State} {P : State → Prop} (a : Move s t)
    (h : ∃ u, Run t u ∧ P u) : ∃ u, Run s u ∧ P u := by
  obtain ⟨u, run, p⟩ := h
  exact ⟨u, .step a run, p⟩

set_option maxRecDepth 4096 in
theorem retry_observed {base hook b} (h : accept base hook b) :
    ∃ s, Run race s ∧ ∃ t, Trace b 1 true 0 s [false] true t ∧
      t.pc 1 = .held ∧ t.hw.mem Y = 1 := by
  refine before (.cpu (i := 0) (by decide) (.cas (by decide) rfl rfl rfl)) ?_
  refine before (.cpu (i := 0) (by decide) (.write rfl)) ?_
  refine before (.cpu (i := 0) (by decide) (.release (q := .idle) (by decide) rfl rfl)) ?_
  refine ⟨_, .refl _, ?_⟩
  generalize hs : advance _ _ _ _ _ _ = s
  have fail : edge b true 0 s = ⟨64,1,false⟩ := by
    unfold edge; rw [edges h, ← hs]; rfl
  let t := retire 1 s [attempt] r0 (edge b true 0 s)
  have ready : Ready 1 s [attempt] r0 := by
    subst s; exact ⟨by decide, rfl, by decide, rfl, rfl, rfl⟩
  have env : ∃ u, Env 1 t u ∧ Ready 1 u [] (upd r0 4 1) ∧ u.hw.mem X = 0 ∧ u.hw.mem Y = 1 := by
    unfold t; rw [fail, ← hs]
    refine ⟨_, .step (j := 0) (by decide) (by decide) .flush
      (.step (j := 0) (by decide) (by decide) .flush (.refl _)),
      ⟨by decide, rfl, by decide, rfl, rfl, rfl⟩, rfl, rfl⟩
  obtain ⟨u, hu, a, free, data⟩ := env
  have win : edge b false (edge b true 0 s).counter u = ⟨22,1,false⟩ := by
    rw [fail]; unfold edge; rw [edges h, free]; rfl
  have log : [false] = [(edge b true 0 s).service] := by rw [fail]
  rw [log]
  refine ⟨_, .retry ready (by rw [fail]) hu (.exit a (by rw [win])), ?_, ?_⟩
  · simp [retire, advance, win]
  · simp only [retire, advance, free, ite_true]; simpa [upd, X, Y] using data

end FormLang.Sys.Tso.Retry
