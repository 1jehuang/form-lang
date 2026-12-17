import FormLang.Stage2.HostedCompileSnapshotRun

/-! Join the compiler to the *same* file service that returned the RAM.
The frame from entry excludes the file service's private windows, the
actual data, and only the caller stores made up to this cut. -/
namespace FormLang.Stage2.HostedCompile.RootCopy
open ProofInbox (Path Root)
open ProofJobs (Cells)
open ProofDriver (RAM)
open HostPath (cells)
open HostedFile (ReadReplies WriteReplies)
open SelfHost (At)

variable {s t : St} {q : Path} {r : Root} {src : Cells} {m : RAM} {regs : Fin 21 → Nat}
  {rd : ReadReplies} {wr : WriteReplies} {f : HostedFile.St} {es : List Event}

/-- The file report followed by the two caller checks. The bytes are
exactly the reported span, with no padding or assumed trailing NUL. -/
def received (m : RAM) : Option Cells :=
  if m 50005 = 1 then
    if m 50006 = 0 ∨ 0 ∈ cells m 3500000 (m 50006) then none else some (cells m 3500000 (m 50006))
  else none

theorem received_none : received m = none ↔ Failed m := by
  unfold received Failed
  split
  · rename_i pass
    split <;> simp_all
  · rename_i fail
    exact iff_of_true rfl (.inl fail)

theorem received_some : received m = some src ↔ m 50005 = 1 ∧ m 50006 = src.length ∧
    At m 3500000 src ∧ src ≠ [] ∧ 0 ∉ src := by
  constructor
  · intro got
    unfold received at got
    split at got <;> try contradiction
    rename_i pass
    split at got <;> try contradiction
    rename_i valid
    cases got
    have len := HostedFile.cells_length m 3500000 (m 50006)
    exact ⟨pass,len.symm,ProofDriver.read_at,fun z => (not_or.mp valid).1
      (len.symm.trans (List.length_eq_zero_iff.mpr z)),(not_or.mp valid).2⟩
  · rintro ⟨pass,len,data,more,clean⟩
    have exactData : cells m 3500000 src.length = src := ProofDriver.read_eq data
    simp only [received,pass,ite_true,len,exactData,List.length_eq_zero_iff,more,clean,false_or,ite_false]

theorem returned (h : Entry.Input s.mem q r) (service : Entry.Served s q r regs rd wr f es)
    (got : received f.mem = some src) (sep : Apart (s.mem 70) q r src) :
    Input q r src (Entry.resume s q r f.mem) := by
  obtain ⟨pass,len,data,more,clean⟩ := received_some.mp got
  have bank := service.registers
  refine ⟨h.valid,bank.kind,bank.base,bank.serial,bank.budget,bank.bound,bank.image,?_,?_,?_,
    h.root.low,h.root.high,sep.copy,pass,len,data,?_,more,clean⟩
  · rw [bank.pathPtr]; exact bank.name
  · rw [bank.name]; exact bank.ext
  · rw [bank.pathPtr]; exact service.path_words (by rw [len]; exact sep.read)
  · rw [← len]; exact service.size

theorem Copied.flags (done : Copied q r src s t) {d : Nat} (old : Entry.Flags s.mem d) :
    Entry.Flags t.mem 21 := by
  have same (a : Nat) (flag : (a ≤ 77 ∧ a ≠ 75) ∨ (12010 ≤ a ∧ a ≤ 12014) ∨ a = 8500000) :
      t.mem a = s.mem a := by
    have hi := done.room
    rw [done.free,done.bound] at hi
    exact done.frame a (by omega) (by omega) (by omega)
  exact ⟨(same _ (by decide)).trans old.output,(same _ (by decide)).trans old.length,
    (same _ (by decide)).trans old.width,done.status,(same _ (by decide)).trans old.isaWords,
    (same _ (by decide)).trans old.sysLength,(same _ (by decide)).trans old.plan,
    (same _ (by decide)).trans old.errorStart,(same _ (by decide)).trans old.errorSize,
    (same _ (by decide)).trans old.capacity,(same _ (by decide)).trans old.rootLength,
    (same _ (by decide)).trans old.payload⟩

/-- Exactly one compiler event, retaining the file invocation's entire
reply. The literal *pointer* survives, not necessarily the literal bytes.
See `Ready.keep` for reuse of other disjoint input strings. -/
structure Ready (s : St) (q : Path) (r : Root) (src : Cells) (reply : RAM) (t : St) : Prop
    extends Copied q r src (Entry.resume s q r reply) t where
  compiler : Run B.entry s B.resolve t [Entry.event s.mem reply]
  continuation : Run B.after_80 (Entry.resume s q r reply) B.resolve t []
  input : Input q r src (Entry.resume s q r reply)
  flags : Entry.Flags t.mem 21
  argPath : t.mem 70 = s.mem 70
  argKind : t.mem 71 = 1
  audit : t.mem 79 = s.mem 79
  literal : t.mem 1013 = s.mem 1013
  fileArgs : t.mem 50000 = 1 + s.mem 79 ∧ t.mem 50001 = s.mem 70 ∧ t.mem 50002 = 3500000 ∧
    t.mem 50003 = 131072 ∧ t.mem 50004 = 1
  ch : t.regs R.ch = 0
  qPtr : t.regs R.q = s.mem 1013
  i : t.regs R.i = 5
  preserved : ∀ a, HostedFile.Caller a → Entry.Outside a → a ≠ 12004 →
    (a < 50000 ∨ 50004 < a) → (a < 3500000 ∨ 3500000 + src.length ≤ a) →
    (a < 400000 ∨ next r src ≤ a) → t.mem a = s.mem a

theorem served (h : Entry.Input s.mem q r) (service : Entry.Served s q r regs rd wr f es)
    (got : received f.mem = some src) (sep : Apart (s.mem 70) q r src) :
    ∃ t, Ready s q r src f.mem t := by
  have input := returned h service got sep
  obtain ⟨t,steps,done⟩ := run input
  have same (a : Nat) (control : a ≤ 71 ∨ a = 79 ∨ a = 1013 ∨ (50000 ≤ a ∧ a ≤ 50004)) :
      t.mem a = Entry.before s.mem a := by
    exact (done.low (by omega) (by omega) (by omega)).trans
      (service.frame a ⟨by omega,by omega,by omega,by omega,by omega⟩ (.inl (by omega)))
  refine ⟨t,done,service.compiler.thenSilent steps,steps,input,done.flags service.flags,
    (same _ (by decide)).trans rfl,(same _ (by decide)).trans h.kind,
    (same _ (by decide)).trans rfl,(same _ (by decide)).trans rfl,?_,?_,?_,?_,?_⟩
  · exact ⟨(same _ (by decide)).trans service.request.mode,(same _ (by decide)).trans service.request.pathPtr,
      (same _ (by decide)).trans service.request.data,(same _ (by decide)).trans service.request.limit,
      (same _ (by decide)).trans service.request.width⟩
  · exact (done.regs _ (by decide) (by decide) (by decide) (by decide)).trans service.registers.ch
  · exact (done.regs _ (by decide) (by decide) (by decide) (by decide)).trans service.registers.q
  · exact (done.regs _ (by decide) (by decide) (by decide) (by decide)).trans service.registers.i
  · intro a caller outside num args data record
    have diag : a ≠ 75 := by have := outside.1; omega
    have port : a ≠ 9999 := by have := caller.slots; omega
    have len : f.mem 50006 = src.length := input.actual
    exact (done.frame a diag num record).trans ((service.frame a caller (by rw [len]; exact data)).trans
      (Entry.before_frame _ a outside port args))

theorem Ready.controls (h : Ready s q r src m t) :
    t.regs R.path = t.mem 70 ∧ t.regs R.kind = t.mem 71 ∧ t.regs R.q = t.mem 1013 :=
  ⟨h.pathPtr.trans h.argPath.symm,h.kind.trans h.argKind.symm,h.qPtr.trans h.literal.symm⟩

/-- The untouched word after the record is still the original driver word,
not just the value in the file reply. -/
theorem Ready.freeWord (h : Ready s q r src m t) : t.mem (t.regs R.free) = s.mem (t.regs R.free) := by
  have lo : 400000 ≤ t.regs R.free := by rw [h.free,next_eq]; omega
  have hi := h.room
  rw [h.bound] at hi
  exact h.preserved _ (HostedFile.caller (by omega) (by omega)) ⟨by omega,by omega,by omega⟩
    (by omega) (by omega) (.inl (by omega)) (.inr (Nat.le_of_eq h.free.symm))

theorem Ready.keep {p : Nat} {xs : Path} (h : Ready s q r src m t)
    (words : Entry.Placed s.mem p xs) (sep : Apart p xs r src) : HostPath.Through t.mem p xs := by
  obtain ⟨clean,data⟩ := HostPath.through_exact.mp words.words
  refine HostPath.through_exact.mpr ⟨clean,(HostedFile.cells_eq ?_).trans data⟩
  intro a hi
  obtain ⟨_,lo,top,off⟩ := words
  obtain ⟨read,copy⟩ := sep
  exact h.preserved _ (HostedFile.caller (by omega) (by omega))
    ⟨by omega,by omega,by omega⟩ (by omega) (by omega) (by omega) (by omega)

theorem served_reject (service : Entry.Served s q r regs rd wr f es) (bad : received f.mem = none) :
    Run B.entry s B.halt (haltState (Entry.resume s q r f.mem)) [Entry.event s.mem f.mem] :=
  service.compiler.thenSilent (reject service.size (received_none.mp bad))

end FormLang.Stage2.HostedCompile.RootCopy
