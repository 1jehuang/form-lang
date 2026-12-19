import FormLang.Backend.X64KernelPrintSites
import FormLang.RuntimeMemory

/-!
# Memory attempts of the linked print path

Enumerate RAM actions at fetch, before testing whether the instruction can
execute. This includes implicit stack accesses and the possible failing byte
load. The stable grant is a caller obligation. The five private stack words
start uninitialized except for the supplied return address. Their changing
initialization is tracked by the machine state, not assumed by the grant.
-/
namespace FormLang.Backend.KernelPrint.Ram

open FormLang.Runtime.Memory (Region Attempt Valid)

structure Grant where
  input : Region
  stack : Region
  diToken : Nat
  spToken : Nat

/-- The initialized predicate of the stack grant is replaced by the current
slot state below. Base is the lowest address available to the nested CALL. -/
structure Owns (g : Grant) (m : Memory) (p n : Nat) : Prop where
  inputLive : g.input.live = true
  inputToken : g.diToken = g.input.token
  inputRead : g.input.readable = true
  inputLimit : g.input.base + g.input.size ≤ 2^64
  start : g.input.base ≤ p
  stop : p + n < g.input.base + g.input.size
  mapped : ∀ a, p ≤ a → a ≤ p+n → (∃ b, m a = some b) → g.input.initialized a
  stackLive : g.stack.live = true
  stackToken : g.spToken = g.stack.token
  stackRead : g.stack.readable = true
  stackWrite : g.stack.writable = true
  stackLimit : g.stack.base + g.stack.size ≤ 2^64
  stackSize : 40 ≤ g.stack.size
  aligned : g.stack.base % 8 = 0
  distinct : g.input.token ≠ g.stack.token
  disjoint : g.input.base + g.input.size ≤ g.stack.base ∨
    g.stack.base + g.stack.size ≤ g.input.base

private def slot (s : State) : Nat → Option Nat
  | 0 => s.link
  | 8 => s.ch
  | 16 => s.ptr
  | 24 => s.saved
  | 32 => some s.back
  | _ => none

private def frame (g : Grant) (s : State) : Region := {g.stack with
  initialized := fun a => ∃ off v, slot s off = some v ∧
    g.stack.base + off ≤ a ∧ a < g.stack.base + off + 8}

private def word (g : Grant) (s : State) (off : Nat) (op : Runtime.Memory.Op) : Attempt :=
  ⟨frame g s, g.spToken, g.stack.base + off, 8, 8, op⟩

def byte (g : Grant) (a : Nat) : Attempt := ⟨g.input, g.diToken, a, 1, 1, .read⟩

/-- An underflow off the bottom of the stack window must not clamp to a
valid slot. Use a deliberately out-of-range offset for malformed frames. -/
private def below (x n : Nat) := if n ≤ x then x - n else 2^64

def access (g : Grant) (s : State) : Op → Option Attempt
  | .pushBP | .call => some (word g s (below s.sp 8) .write)
  | .saveDI | .saveAX => some (word g s (below s.bp 8) .write)
  | .getPtr => some (word g s (below s.bp 8) .read)
  | .byteAtAX => some (byte g s.ax)
  | .saveCh => some (word g s (below s.bp 16) .write)
  | .getCh | .argCh => some (word g s (below s.bp 16) .read)
  | .leave => some (word g s s.bp .read)
  | .ret => some (word g s s.sp .read)
  | .setBP | .reserve | .setCX _ | .zeroAX | .cmp | .je | .setAL _ | .out | .clear
  | .movDI | .add | .jmp => none

variable {g : Grant} {m : Memory} {p n : Nat} {s t : State} {op : Op} {e : Attempt}

private theorem writeOK (h : Owns g m p n) {k} (aligned : k % 8 = 0) (hi : k ≤ 32) :
    Valid (2^64) (word g s k .write) := by
  have size := h.stackSize
  exact ⟨h.stackLive, h.stackToken, h.stackLimit, Nat.zero_lt_succ _, Nat.zero_lt_succ _,
    by simp [word, Nat.add_mod, h.aligned, aligned], Nat.le_add_right _ _,
    by change g.stack.base + k + 8 ≤ g.stack.base + g.stack.size; omega, h.stackWrite⟩

private theorem readOK (h : Owns g m p n) {k v} (aligned : k % 8 = 0) (hi : k ≤ 32)
    (ready : slot s k = some v) : Valid (2^64) (word g s k .read) := by
  have size := h.stackSize
  refine ⟨h.stackLive, h.stackToken, h.stackLimit, Nat.zero_lt_succ _, Nat.zero_lt_succ _,
    by simp [word, Nat.add_mod, h.aligned, aligned], Nat.le_add_right _ _,
    by change g.stack.base + k + 8 ≤ g.stack.base + g.stack.size; omega, h.stackRead, ?_⟩
  intro i hi
  exact ⟨k, v, ready, Nat.le_add_right _ _, Nat.add_lt_add_left hi _⟩

theorem byteOK (h : Owns g m p n) {a} (lo : p ≤ a) (hi : a ≤ p+n)
    (ok : ∃ b, m a = some b) : Valid (2^64) (byte g a) := by
  refine ⟨h.inputLive, h.inputToken, h.inputLimit, Nat.zero_lt_succ _, Nat.zero_lt_succ _,
    Nat.mod_one _, Nat.le_trans h.start lo, Nat.succ_le_of_lt (Nat.lt_of_le_of_lt hi h.stop), h.inputRead, ?_⟩
  intro i lt
  change i < 1 at lt
  rw [show i = 0 by omega, Nat.add_zero]
  exact h.mapped a lo hi ok

private theorem single (h : Owns g m p n) (exec : act m s op = some t)
    (known : ∀ a ∈ t.reads, p ≤ a ∧ a ≤ p+n ∧ ∃ b, m a = some b)
    (event : access g s op = some e) : Valid (2^64) e := by
  cases op <;> simp only [access, Option.some.injEq, reduceCtorEq] at event <;> subst e
  all_goals simp only [act, guard, Option.bind_eq_bind, Option.pure_def] at exec
  case byteAtAX =>
    obtain ⟨_, _, result⟩ := Option.bind_eq_some_iff.mp exec
    cases Option.some.inj result
    obtain ⟨lo, hi, seen⟩ := known s.ax (by simp)
    exact byteOK h lo hi seen
  case ret =>
    split at exec
    · rename_i eq
      obtain ⟨v, ready, _⟩ := Option.bind_eq_some_iff.mp exec
      rw [beq_iff_eq.mp eq]
      exact readOK h (by decide) (by decide) (v := v) ready
    · split at exec
      · rename_i eq
        rw [beq_iff_eq.mp eq]
        exact readOK h (by decide) (by decide) (v := s.back) rfl
      · contradiction
  all_goals
    split at exec
    · rename_i eq
      rw [beq_iff_eq.mp eq]
      first
      | exact writeOK h (by decide) (by decide)
      | simp only [Option.bind_eq_some_iff, Option.some.injEq] at exec
        obtain ⟨_, _, v, ready, _⟩ := exec
        exact readOK h (by decide) (by decide) (v := v) ready
    · contradiction

/-- The next instruction's attempt, not its success, at any prefix before the
return. In particular the access that would cause a fault is not discarded. -/
def Attempted (image : ByteArray) (g : Grant) (m : Memory) (s : State) (steps : Nat)
    (e : Attempt) : Prop :=
  ∃ j u i, j < steps ∧
    fileRun image m j {s with pc := puts, sp := 32, reads := [], port := []} = some u ∧
    fetch u.pc = some i ∧ access g u i = some e

theorem every_attempt {image xs} (accepted : admit image = true)
    (h : Owns g m s.di xs.length) (spec : Contract image m s xs)
    (attempted : Attempted image g m s (23 * xs.length + 14) e) : Valid (2^64) e := by
  obtain ⟨j, u, i, lt, before, fetched, event⟩ := attempted
  obtain ⟨v, after, known⟩ := spec.2 (j+1) lt
  rw [fileRun_eq accepted] at before after
  rw [chain before 1, run, step, fetched] at after
  have success : act m u i = some v := by
    simpa [run] using after
  exact single h success known event

/-- Only the caller's return is initialized on entry. Other saved values and
scratch slots are marked absent until the code itself writes them. -/
def entry (s : State) (r : Site.Row) : State :=
  {s with di := r.ptr, back := r.usePC+9, saved := none, ch := none, ptr := none, link := none}

/-- At each checked invocation: same behavior, same lower bound and validity
of every data and stack access. The ELF does not grant authority by itself. -/
theorem installed_safe {image r} (checked : Site.accepts image r = true)
    (maps : ∀ a, Site.ro ≤ a → a < Site.roEnd → m a = Site.data image a)
    (h : Owns g m r.ptr r.bytes.length) (s : State) :
    Contract image m (entry s r) r.bytes ∧
      ∀ e, Attempted image g m (entry s r) (23 * r.bytes.length + 14) e → Valid (2^64) e := by
  have spec := (Site.checked checked m maps (entry s r)).2.2
  have code : admit image = true := by
    simp only [Site.accepts, Bool.and_eq_true] at checked
    exact checked.1.1.1
  exact ⟨spec, fun _ ev => every_attempt code h spec ev⟩

/-- A *single* safe implementation dominates every rival on every such input,
including rivals with unsafe probes. The one metric here is input-byte probes.
This does not compare stack operations, timings or competitors with length hints. -/
theorem safe_replacement {image} (accepted : admit image = true) (p : Nat) :
    ∃ winner : Rival p, ∀ (s : State) (m : Memory) (xs : List UInt8) (g : Grant),
      p + xs.length + 1 < 2^64 → Literal m p xs → Owns g m p xs.length →
      let start := {s with
        pc := puts, di := p, sp := 32, reads := [], port := []
        ch := none, ptr := none, saved := none, link := none}
      let steps := 23 * xs.length + 14
      (∃ t, fileRun image m steps start = some t ∧ t.reads.reverse = winner.reads m ∧
        t.port.reverse = winner.port m) ∧
      (∀ e, Attempted image g m start steps e → Valid (2^64) e) ∧
      (∀ competitor : Rival p, (winner.reads m).length ≤ (competitor.reads m).length) := by
  refine ⟨reference p, ?_⟩
  intro s mem xs grant room lit owns start steps
  have matchRef := inspect_exact lit (2^64-p) (by omega)
  have spec : Contract image mem start xs := linked accepted _ _ _ room lit
  refine ⟨?_, fun _ ev => every_attempt accepted owns spec ev, ?_⟩
  · obtain ⟨t, ran, result⟩ := execute mem start xs (by change p + xs.length < _; omega) lit
    rw [fileRun_eq accepted]
    refine ⟨t, ran, ?_, ?_⟩
    · simp [result.addresses, start, reference, matchRef]
    · simp [result.bytes, start, reference, matchRef]
  · intro competitor
    simpa [reference, matchRef] using lower competitor lit room

/-- Non-vacuity control: before the sixth instruction the first probe has
already been selected. It is counted even on a completely absent input. -/
theorem first_probe {image} (accepted : admit image = true) (m : Memory) (s : State) (g : Grant) :
    Attempted image g m s 14 (byte g s.di) ∧
    (m s.di = none → fileRun image m 6 {s with pc := puts, sp := 32, reads := [], port := []} = none) := by
  let empty := {s with reads := [], port := []}
  let start := {empty with pc := puts, sp := 32}
  let top := head {empty with saved := some s.bp} s.di
  let u := {top with pc := puts+16, ax := s.di}
  have before : run m 5 start = some u := by
    rw [chain (enter m empty) 1]
    change run m 1 top = some u
    have load : fetch top.pc = some .getPtr := by change fetch (puts+12) = _; rfl
    rw [run, step, load]
    simp only [Option.bind_some, act, top, head, guard, beq_self_eq_true, ↓reduceIte,
      Option.bind_eq_bind, Option.pure_def, run]
    rfl
  have got : fetch u.pc = some .byteAtAX := by change fetch (puts+16) = _; rfl
  refine ⟨⟨5, u, .byteAtAX, by decide, ?_, got, rfl⟩, ?_⟩
  · rw [fileRun_eq accepted]; exact before
  · intro missing
    rw [fileRun_eq accepted]
    change run m 6 start = none
    rw [chain before 1, run, step, got]
    simp only [Option.bind_some, act, show u.ax = s.di by rfl, missing]
    rfl

/-- The first input attempt cannot be excused by successful decoding or by a
subsequent fault. A stale token, a dead region or an uninitialized byte fails
exactly the same validity predicate used by the positive theorem. -/
theorem invalid_first {image} (accepted : admit image = true) (m : Memory) (s : State)
    (bad : g.diToken ≠ g.input.token ∨ g.input.live = false ∨ ¬g.input.initialized s.di) :
    ∃ e, Attempted image g m s 14 e ∧ ¬Valid (2^64) e := by
  refine ⟨_, (first_probe accepted m s g).1, ?_⟩
  intro valid
  obtain ⟨live, via, _, _, _, _, _, _, _, initialized⟩ := valid
  rcases bad with wrong | dead | absent
  · exact wrong via
  · exact Bool.false_ne_true (dead.symm.trans live)
  · exact absent (initialized 0 (Nat.zero_lt_succ _))

/-- Consistency check only, not authority for a real stack. The model can be
instantiated even with no initialized input outside the admitted slice. -/
theorem grant_exists {image r} (checked : Site.accepts image r = true) :
    ∃ g, Owns g (Site.data image) r.ptr r.bytes.length := by
  simp only [Site.accepts, Bool.and_eq_true, decide_eq_true_eq] at checked
  have hi := checked.1.2.2.1
  unfold Site.roEnd Site.ro at hi
  have bound : r.ptr + (r.bytes.length + 1) ≤ 2^64 := by omega
  have separation : r.ptr + (r.bytes.length + 1) ≤ 0x400000 := by omega
  let input : Region := ⟨1, r.ptr, r.bytes.length+1, true, true, false, false,
    fun a => r.ptr ≤ a ∧ a ≤ r.ptr + r.bytes.length ∧ ∃ b, Site.data image a = some b⟩
  let stack : Region := ⟨2, 0x400000, 40, true, true, true, false, fun _ => False⟩
  exact ⟨⟨input,stack,1,2⟩, rfl, rfl, rfl, bound, Nat.le_refl _,
    Nat.lt_succ_self (r.ptr + r.bytes.length), fun _ start stop hx => ⟨start, stop, hx⟩,
    rfl, rfl, rfl, rfl, show 0x400000 + 40 ≤ (2:Nat)^64 by decide, Nat.le_refl _,
    show (0x400000:Nat) % 8 = 0 by decide, show (1:Nat) ≠ 2 by decide, Or.inl separation⟩

end FormLang.Backend.KernelPrint.Ram
