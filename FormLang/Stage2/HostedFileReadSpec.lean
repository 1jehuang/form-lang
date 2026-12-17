import FormLang.Stage2.HostedFileMeasure
import FormLang.Stage2.HostedFileStat

/-!
# Slot 20: observable input contract

The five bounded packets in `ReadReplies` do not choose the path. The
entry size (not the caller limit) determines the division, the descriptor
must be regular with the same device, inode and size, and the size+1 probe
and close have separate return checks. In particular, the two closes in
`files.form` are alternative sites for a single action.
-/
namespace FormLang.Stage2.HostedFile.Read
open HostPort
open HostPacking (Span)

def span (s : St) (o : ReadReplies) : Option Span :=
  HostPacking.measure (s.regs R.data) o.entry.fields.size (s.regs R.width)

def count (s : St) (o : ReadReplies) : Nat := ((span s o).getD ⟨0, 0⟩).count

def accepted (s : St) (o : ReadReplies) : Bool :=
  o.entry.regular && decide (o.entry.fields.size ≤ s.regs R.size) && (span s o).isSome

def identified (o : ReadReplies) : Bool :=
  o.descriptor.regular && decide (o.descriptor.fields.id = o.entry.fields.id)

def checked (o : ReadReplies) : Bool :=
  identified o && decide (o.descriptor.fields.size = o.entry.fields.size)

def reached (s : St) (o : ReadReplies) : Bool :=
  accepted s o && decide (o.openRead.rc ≤ 2147483647) && checked o

def ok (s : St) (o : ReadReplies) : Bool :=
  reached s o && decide (o.input.rc = o.entry.fields.size) && decide (o.close.rc = 0)

def error (s : St) (o : ReadReplies) : Nat :=
  if o.entry.regular then
    if o.entry.fields.size > s.regs R.size then 5
    else if (span s o).isSome then
      if o.openRead.rc ≤ 2147483647 ∧ identified o then if ok s o then 0 else 5 else 4
    else 3
  else 4

def entryActions (s : St) (o : ReadReplies) : List Action :=
  statActions (.input (decide (s.regs R.mode = 1))) o.entry

def openActions (s : St) (o : ReadReplies) : List Action :=
  .meta (.openRead (decide (s.regs R.mode = 1))) o.openRead ::
    if o.openRead.rc > 2147483647 then [] else statActions (.descriptor o.openRead.rc) o.descriptor

def ioActions (o : ReadReplies) : List Action :=
  (if checked o then [.io .input o.openRead.rc o.entry.fields.size o.input] else []) ++
    [.io .close o.openRead.rc o.entry.fields.size o.close]

def prefixActions (s : St) (o : ReadReplies) : List Action :=
  entryActions s o ++ if accepted s o then
    openActions s o ++ (if o.openRead.rc > 2147483647 then [] else ioActions o)
  else []

def actions (s : St) (o : ReadReplies) : List Action :=
  prefixActions s o ++ if ok s o ∧ count s o ≠ 0 then
    [.unpack (s.regs R.data) 10000000 (count s o) (s.regs R.width)] else []

variable {s t : St} {o : ReadReplies} {es : List Event}

theorem accepted_iff : accepted s o = true ↔ o.entry.regular = true ∧
    o.entry.fields.size ≤ s.regs R.size ∧ (span s o).isSome = true := by
  simp only [accepted, Bool.and_eq_true, decide_eq_true_eq, and_assoc]

theorem reached_iff : reached s o = true ↔ accepted s o = true ∧
    o.openRead.rc ≤ 2147483647 ∧ checked o = true := by
  simp only [reached, Bool.and_eq_true, decide_eq_true_eq, and_assoc]

theorem ok_iff : ok s o = true ↔ o.entry.regular = true ∧ o.entry.fields.size ≤ s.regs R.size ∧
    (span s o).isSome = true ∧ o.openRead.rc ≤ 2147483647 ∧ o.descriptor.regular = true ∧
    o.descriptor.fields.id = o.entry.fields.id ∧ o.descriptor.fields.size = o.entry.fields.size ∧
    o.input.rc = o.entry.fields.size ∧ o.close.rc = 0 := by
  simp only [ok, reached_iff, accepted_iff, checked, identified, Bool.and_eq_true, decide_eq_true_eq,
    and_assoc]

/-- Before the final output unpack, the whole caller window and even the
pass / actual words are preserved. Only the diagnostic and missing flag
can change among the status words. -/
structure Protected (i : Nat) : Prop where
  slots : i < 9980 ∨ 9999 < i
  diag : i ≠ 50007
  flag : i ≠ 50008
  stack : i < 50020 ∨ 50044 ≤ i
  stat : i < 54000 ∨ 55000 < i
  buf : i < 10000000 ∨ 12000000 ≤ i

theorem caller {i : Nat} (lo : 100000 ≤ i) (hi : i < 10000000) : Protected i :=
  ⟨.inr (by omega), by omega, by omega, .inr (by omega), .inr (by omega), .inl hi⟩

structure Post (s : St) (o : ReadReplies) (t : St) (es : List Event) : Prop where
  pass : t.mem 50005 = if ok s o then 1 else 0
  actual : t.mem 50006 = if ok s o then o.entry.fields.size else 0
  error : t.mem 50007 = Read.error s o
  missing : t.mem 50008 = if o.entry.rc = Stat.enoent then 1 else 0
  command : ∀ {i}, Protected i → ∀ e ∈ es, e.before i = s.mem i
  unchanged : ∀ {i}, Protected i → i ≠ 50005 → i ≠ 50006 →
    (ok s o = false ∨ i < s.regs R.data ∨ s.regs R.data + count s o ≤ i) → t.mem i = s.mem i
  cells : ok s o = true → HostPath.cells t.mem (s.regs R.data) (count s o) =
    HostPacking.unpack (s.regs R.width) (bytes o.input.words 10000000 o.entry.fields.size) (count s o)

theorem Post.pass_iff (h : Post s o t es) : t.mem 50005 = 1 ↔ ok s o = true := by
  rw [h.pass]; cases ok s o <;> simp

theorem Post.missing_iff (h : Post s o t es) : t.mem 50008 = 1 ↔ o.entry.rc = Stat.enoent := by
  rw [h.missing]; split <;> simp_all

theorem Post.before (h : Post s o t es) (e : Event) (he : e ∈ es) (i : Nat)
    (lo : 51000 ≤ i) (hi : i < 54000) : e.before i = s.mem i :=
  h.command ⟨.inr (by omega), by omega, by omega, .inr (by omega), .inl hi, .inl (by omega)⟩ e he

theorem Post.caller_before (h : Post s o t es) (e : Event) (he : e ∈ es) (i : Nat)
    (lo : 100000 ≤ i) (hi : i < 10000000) : e.before i = s.mem i := h.command (caller lo hi) e he

theorem Post.frame (h : Post s o t es) (i : Nat) (lo : 100000 ≤ i) (hi : i < 10000000)
    (off : ok s o = false ∨ i < s.regs R.data ∨ s.regs R.data + count s o ≤ i) : t.mem i = s.mem i :=
  h.unchanged (caller lo hi) (by omega) (by omega) off

theorem Post.keeps (h : Post s o t es) (i : Nat) (slots : i < 9980 ∨ 9999 < i)
    (status : i < 50005 ∨ 50008 < i) (stack : i < 50020 ∨ 50044 ≤ i)
    (stat : i < 54000 ∨ 55000 < i) (away : i < 100000 ∨ 12000000 ≤ i) : Keeps s t es i := by
  have prot : Protected i := ⟨slots, by omega, by omega, stack, stat, by omega⟩
  refine ⟨h.unchanged prot (by omega) (by omega) ?_, h.command prot⟩
  cases good : ok s o with
  | false => exact .inl rfl
  | true =>
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (ok_iff.mp good).2.2.1
    obtain ⟨_, _, lo, _, hi, _⟩ := HostPacking.measure_exact.mp ha
    right
    rw [count, ha, Option.getD_some]
    omega

end FormLang.Stage2.HostedFile.Read
