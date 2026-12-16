import FormLang.Stage2.LinuxMetadataCalls

/-! The input-facing sites of `files.form`: first stat (with the optional
ENOENT flag), measurement, open, descriptor stat, read and close. The path
is supplied at the command boundary. Both no-follow choices are made by
the same request bit. A later disappearance is *not* the missing-input
signal. As on publication the caller between sites is a source model. -/
namespace FormLang.Stage2.LinuxMetadata
open Backend.X64 (XSt)
open LinuxFile (Reply Window WithClose ReadOS inputResult)
open HostPacking (Span measure)

structure Request where
  follow : Bool
  data : Nat
  limit : Nat
  width : Nat

def Request.valid (q : Request) := decide (q.limit ≤ 8388608 ∧ HostPacking.Width q.width)

structure Input where
  path : Stat
  opened : Reply
  file : Stat
  r : Reply
  c : Reply
  before : Window r.frame 10000000
  after : Window c.frame 10000000

structure Selection where
  fd : Nat
  size : Nat
  span : Span

structure Reader extends Selection where
  start : Cursor

def window (q : Request) (rc : Nat) (v : Fields) : Option Span :=
  if regular rc v && decide (v.size ≤ q.limit) then measure q.data v.size q.width else none

def matchesFile (v : Fields) (rc : Nat) (w : Fields) :=
  regular rc w && identical w.id v.id && w.size == v.size

/-- Only the opened descriptor needs closing on an identity or size
mismatch. A failed open does not authorize close on that result. -/
def ReadOpen (p : Input) (q : Request) (x : Cursor) (v : Fields) (s : Span)
    (next : Option Reader) : Prop :=
  ∃ f, Ran x (.openRead q.follow) p.opened f ∧
    if f.value > 2147483647 then next = none
    else ∃ z, Ran f.next (.descriptor f.value) p.file.reply z ∧
      if matchesFile v z.value (p.file.fields z) then
        next = some ⟨⟨f.value, v.size, s⟩, p.file.next z⟩
      else (∃ c, Transfer (p.file.next z) .close f.value v.size p.c c) ∧ next = none

/-- `missing` is the source-level bit [50008]. With a valid size/width
request we begin at the supplied path, after pathname checking. -/
def ReadStart (x : Cursor) (p : Input) (q : Request) (missing : Bool) (next : Option Reader) : Prop :=
  if q.valid then
    ∃ u, Ran x (.input q.follow) p.path.reply u ∧ missing = (u.value == 18446744073709551614) ∧
      match window q u.value (p.path.fields u) with
      | none => next = none
      | some s => ReadOpen p q (p.path.next u) (p.path.fields u) s next
  else missing = false ∧ next = none

private theorem readOpen_run (p q x v s) : ∃ next, ReadOpen p q x v s next := by
  obtain ⟨f, fd, _⟩ := run x (.openRead q.follow) p.opened
  by_cases bad : f.value > 2147483647
  · exact ⟨none, f, fd, by rw [ite_eq_left bad]⟩
  obtain ⟨z, stat, _⟩ := run f.next (.descriptor f.value) p.file.reply
  by_cases same : matchesFile v z.value (p.file.fields z) = true
  · refine ⟨some ⟨⟨f.value, v.size, s⟩, p.file.next z⟩, f, fd, ?_⟩
    rw [ite_eq_right bad]
    exact ⟨z, stat, by rw [ite_eq_left same]⟩
  · refine ⟨none, f, fd, ?_⟩
    rw [ite_eq_right bad]
    refine ⟨z, stat, ?_⟩
    rw [ite_eq_right same]
    exact ⟨transfer .., rfl⟩

theorem readStart_run (x p q) : ∃ missing next, ReadStart x p q missing next := by
  by_cases valid : q.valid = true
  · obtain ⟨u, path, _⟩ := run x (.input q.follow) p.path.reply
    cases span : window q u.value (p.path.fields u) with
    | none =>
      refine ⟨u.value == 18446744073709551614, none, ?_⟩
      rw [ReadStart, ite_eq_left valid]
      exact ⟨u, path, rfl, by rw [span]⟩
    | some s =>
      obtain ⟨next, steps⟩ := readOpen_run p q (p.path.next u) (p.path.fields u) s
      refine ⟨u.value == 18446744073709551614, next, ?_⟩
      rw [ReadStart, ite_eq_left valid]
      exact ⟨u, path, rfl, by rw [span]; exact steps⟩
  · exact ⟨false, none, by rw [ReadStart, ite_eq_right valid]; exact ⟨rfl, rfl⟩⟩

/-- Preflight projection from raw replies, independently of any RET state. -/
def Input.selected (p : Input) (q : Request) : Option Selection :=
  if q.valid then
    (window q (p.path.reply.x.r 0) p.path.raw).bind fun s =>
      if p.opened.x.r 0 > 2147483647 then none
      else if matchesFile p.path.raw (p.file.reply.x.r 0) p.file.raw then
        some ⟨p.opened.x.r 0, p.path.raw.size, s⟩
      else none
  else none

variable {p : Input} {q : Request} {x : Cursor} {next : Option Reader} {missing : Bool}

private theorem ReadOpen.exact {v s} (h : ReadOpen p q x v s next) :
    next.map Reader.toSelection =
      if p.opened.x.r 0 > 2147483647 then none
      else if matchesFile v (p.file.reply.x.r 0) p.file.raw then some ⟨p.opened.x.r 0, v.size, s⟩
      else none := by
  obtain ⟨f, fd, rest⟩ := h
  rw [← fd.value]
  split at rest
  · rename_i bad
    rw [ite_eq_left bad, rest]; rfl
  · rename_i good
    obtain ⟨z, stat, tail⟩ := rest
    rw [ite_eq_right good, ← stat.value, ← stat.fields]
    split at tail
    · rename_i same
      rw [ite_eq_left same, tail]; rfl
    · rename_i bad
      rw [ite_eq_right bad, tail.2]; rfl

theorem ReadStart.exact (h : ReadStart x p q missing next) :
    (missing = true ↔ q.valid ∧ p.path.reply.x.r 0 = 18446744073709551614) ∧
      next.map Reader.toSelection = p.selected q := by
  unfold ReadStart at h
  unfold Input.selected
  split at h
  · rename_i valid
    obtain ⟨u, path, bit, rest⟩ := h
    rw [ite_eq_left valid, ← path.value, ← path.fields]
    refine ⟨by simp [bit, valid], ?_⟩
    split at rest
    · rename_i bad
      rw [bad, rest]; rfl
    · rename_i s span
      rw [span, Option.bind_some]
      exact rest.exact
  · rename_i bad
    simp [bad, h.1, h.2]

theorem ReadStart.saved {a} (h : ReadStart x p q missing (some a)) :
    q.limit ≤ 8388608 ∧ a.size ≤ q.limit ∧ measure q.data a.size q.width = some a.span ∧
    a.fd = p.opened.x.r 0 ∧ a.fd ≤ 2147483647 ∧ p.file.raw.id = p.path.raw.id ∧
    p.file.raw.size = a.size ∧ a.size = p.path.raw.size := by
  have eq : p.selected q = some a.toSelection := h.exact.2.symm
  unfold Input.selected at eq
  split at eq <;> try contradiction
  rename_i valid
  obtain ⟨s, span, eq⟩ := Option.bind_eq_some_iff.mp eq
  unfold window at span
  split at span <;> try contradiction
  rename_i within
  split at eq <;> try contradiction
  rename_i fd
  split at eq <;> try contradiction
  rename_i same
  simp only [Request.valid, matchesFile, Bool.and_eq_true, decide_eq_true_eq,
    identical_iff, beq_iff_eq] at valid within same
  cases a with
  | mk sel start =>
    cases Option.some.inj eq
    exact ⟨valid.1, within.2, span, rfl, Nat.le_of_not_gt fd, same.1.2, same.2, rfl⟩

/-- Only reached read sites carry transfer snapshots. The close always
executes from the preceding read's result, including on short reads. -/
def InputTrace (x : Cursor) (p : Input) (q : Request) (missing : Bool)
    (reached : Option (Reader × XSt)) (out : Option (List Nat)) : Prop :=
  ReadStart x p q missing (reached.map Prod.fst) ∧
    match reached with
    | none => out = none
    | some (a, u) => ∃ z, WithClose a.start.frame a.start.x .input a.fd a.size p.r p.c u z ∧
        out = inputResult p.r.frame p.c.frame a.fd a.size q.width a.span u z p.after

theorem input_run (x p q) : ∃ missing reached out, InputTrace x p q missing reached out := by
  obtain ⟨missing, start, steps⟩ := readStart_run x p q
  cases start with
  | none => exact ⟨missing, none, none, steps, rfl⟩
  | some a =>
    obtain ⟨u, z, pair⟩ := LinuxFile.run_close a.start.hit .input a.fd a.size p.r p.c
    exact ⟨missing, some (a, u), _, steps, z, pair, rfl⟩

variable {reached : Option (Reader × XSt)} {out : Option (List Nat)}

theorem InputTrace.missing_iff (h : InputTrace x p q missing reached out) :
    (missing = true ↔ q.valid ∧ p.path.reply.x.r 0 = 18446744073709551614) ∧
    (missing = true → reached = none ∧ out = none) := by
  obtain ⟨bit, eq⟩ := h.1.exact
  refine ⟨bit, fun miss => ?_⟩
  obtain ⟨_, enoent⟩ := bit.mp miss
  have rejected : p.selected q = none := by simp [Input.selected, window, regular, enoent]
  rw [rejected] at eq
  cases reached with
  | none => exact ⟨rfl, h.2⟩
  | some a => contradiction

/-- The path stat size need not agree with the descriptor length a priori.
Only the descriptor stat is assumed coherent with its actual contents. -/
structure InputOS (p : Input) (a : Reader) (u : XSt) (o : HostFile.Read) (err : Option (Fin 4095)) : Prop where
  entry : o.entry = p.path.raw.id
  descriptor : o.descriptor = p.file.raw.id
  size : o.size = p.path.raw.size
  contents : o.contents.length = p.file.raw.size
  io : ReadOS o a.fd a.span.last err p.r p.c u p.before p.after

theorem InputTrace.exact {o err} (h : InputTrace x p q missing reached out)
    (os : ∀ a u, reached = some (a, u) → InputOS p a u o err) :
    out = if reached.isSome ∧ err = none then HostFile.read q.data q.limit q.width o else none := by
  cases reached with
  | none => exact h.2
  | some pair =>
    obtain ⟨a, u⟩ := pair
    have start : ReadStart x p q missing (some a) := h.1
    obtain ⟨cap, within, span, _, _, same, stable, size⟩ := start.saved
    obtain ⟨z, trace, eq⟩ := h.2
    have service := os a u rfl
    have len := size.trans service.size.symm
    rw [len] at eq span within trace
    rw [eq, LinuxFile.read_refines a.start.hit trace service.io within cap span
      (service.descriptor.trans (same.trans service.entry.symm))
      (service.contents.trans (stable.trans len))]
    simp

end FormLang.Stage2.LinuxMetadata
