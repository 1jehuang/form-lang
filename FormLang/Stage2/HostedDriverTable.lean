import FormLang.Stage2.HostedDriverTableText
import FormLang.Stage2.HostedDriverSource
import FormLang.Stage2.HostedCompileEntryInit

/-! The silent slot 22 prologue of `bootstrap/driver.form`, ending at
`options`. The named state starts with the resource bytes and their NUL
already loaded. This does not prove launcher initialization, argv placement,
service behavior or physical execution. -/
namespace FormLang.Stage2.HostedDriver.Table
open SelfHost SelfHost.Stage1
open ProofInbox (suffix)

/-- Nonempty byte words, including room for the terminator in the table area. -/
structure Span (m : Mem) (p n : Nat) : Prop where
  low : 300000 ≤ p
  high : p + n < 332768
  positive : 0 < n
  bytes : ∀ i, i < n → m (p+i) < 256

variable {rs : List Row} {m : Mem} {t : St}

private theorem span {index id : Nat} {value : List Nat} (h : Literal codes rs)
    (done : Complete m 0 300000 rs t) (hit : Identifies rs index id value) :
    Span t.mem (t.mem (1000+id)) (t.mem (2000+id)) := by
  obtain ⟨r,post,split,rfl,rfl⟩ := hit
  obtain ⟨ptr,len,words⟩ := done.layout _ r post split
  have mem : r ∈ rs := by rw [split]; simp
  have nonempty := (h.ordered.member mem).1.nonempty
  have eq := congrArg raw split
  rw [raw_append,raw_cons] at eq
  have size : (raw rs).length = 22122 := by rw [← h.exactWords,h.size]
  rw [eq,List.length_append,List.length_append,r.size] at size
  rw [ptr,len]
  refine ⟨by omega,by omega,List.length_pos_iff.mpr nonempty,?_⟩
  intro i hi
  rw [(At_append.mp words).1 i hi]
  have inside : r.value[i] ∈ raw rs := by
    rw [eq]
    refine List.mem_append.mpr (.inr (List.mem_append.mpr (.inl ?_)))
    simp [Row.raw,List.getElem_mem]
  exact Nat.lt_of_le_of_lt (h.small _ inside) (by decide)

private theorem suffix_words (h : Literal codes rs) (done : Complete m 0 300000 rs t) :
    t.mem 1013 = 300157 ∧ t.mem 2013 = suffix.length ∧
    At t.mem (t.mem 1013) (Artifact.codes suffix ++ [0]) := by
  obtain ⟨r,post,split,id,value⟩ := h.suffix
  obtain ⟨ptr,len,words⟩ := done.layout _ r post split
  rw [id,h.offset] at ptr
  rw [id,value,Artifact.codes,List.length_map] at len
  rw [value,h.offset] at words
  refine ⟨ptr,len,?_⟩
  rw [show t.mem 1013 = 300157 from ptr]
  exact words

private theorem through {p : Nat} {xs : Artifact.Bytes} (nz : 0 ∉ xs)
    (input : At m p (Artifact.codes xs ++ [0])) : HostPath.Through m p xs := by
  induction xs generalizing p with
  | nil => exact (At_cons.mp input).1
  | cons b bs ih =>
    rw [List.mem_cons,not_or] at nz
    obtain ⟨head,tail⟩ := At_cons.mp input
    exact ⟨head,Ne.symm nz.1,ih nz.2 tail⟩

/-- The layout field retains the same checked witness for every row, not
just the three entries projected for ordinary compilation and reporting. -/
structure Indexed (m : Mem) (t : St) : Prop where
  p : t.regs R.p = 300000 + codes.length
  status : t.mem 64 = 1
  literal : HostedCompile.Entry.Placed t.mem (t.mem 1013) suffix
  low : 300000 ≤ t.mem 1013
  high : t.mem 1013 + suffix.length < 332768
  pointer : t.mem 1013 = 300157
  length : t.mem 2013 = suffix.length
  words : At t.mem (t.mem 1013) (Artifact.codes suffix ++ [0])
  elf : Span t.mem (t.mem 1010) (t.mem 2010)
  bytes : Span t.mem (t.mem 1141) (t.mem 2141)
  bounded : HostPort.Bounded t.mem
  frame : ∀ i, i ≠ 64 → (i < 1000 ∨ 3000 ≤ i) →
    (i < 300000 ∨ 300000 + codes.length ≤ i) → t.mem i = m i
  layout : ∃ rs, Literal codes rs ∧ Complete (Isa.upd m 64 1) 0 300000 rs t

private theorem indexed (h : Literal codes rs) (done : Complete (Isa.upd m 64 1) 0 300000 rs t) :
    Indexed m t := by
  obtain ⟨ptr,len,words⟩ := suffix_words h done
  have lo : 300000 ≤ t.mem 1013 := by rw [ptr]; decide
  have hi : t.mem 1013 + suffix.length < 332768 := by rw [ptr]; decide
  have placed : HostedCompile.Entry.Placed t.mem (t.mem 1013) suffix :=
    ⟨through (by decide) words,by omega,by omega,.inl (by omega)⟩
  refine ⟨?_,?_,placed,lo,hi,ptr,len,words,span h done h.elf,span h done h.bytes,
    done.bounded,?_,rs,h,done⟩
  · rw [h.exactWords]; exact done.cursor
  · exact done.frame 64 (.inl (by decide)) (.inl (by decide)) (.inl (by decide))
  · intro i status table text
    rw [h.exactWords] at text
    exact (done.frame i (by omega) (by omega) text).trans (ite_eq_right status)

/-- No initial register, length-table or exit-word conditions. The
required zeroes are confined to the pointer table. -/
theorem options (s : St) (bounded : HostPort.Bounded s.mem)
    (text : At s.mem 300000 (codes ++ [0]))
    (empty : ∀ i, 1000 ≤ i → i < 2000 → s.mem i = 0) :
    ∃ t, Run B.entry s B.options t [] ∧ Indexed s.mem t := by
  obtain ⟨rs,h⟩ := literal
  let u := setReg (store s 64 1) R.p 300000
  have enter : Run B.entry s B.line u [] := Run.slot (Run.assign trivial (Run.label Run.refl))
  have room : 300000 + (raw rs).length ≤ 332768 := by rw [← h.exactWords,h.size]; decide
  have input : At u.mem 300000 (raw rs ++ [0]) := by
    rw [← h.exactWords]
    exact At_upd_out text (.inl (by decide))
  have fresh : ∀ i, 0 < i → i < 1000 → u.mem (1000+i) = 0 := by
    intro i _ hi
    change Isa.upd s.mem 64 1 (1000+i) = 0
    rw [upd_apply,ite_eq_right (by omega)]
    exact empty _ (by omega) (by omega)
  obtain ⟨t,run,done⟩ := h.ordered.run (s := u) (p := 300000) rfl (by decide) room input fresh
    (bounded.upd 64 (v := 1) (by decide))
  exact ⟨t,enter.thenSilent run,indexed h done⟩

/-- Both program and resource bytes are those of this same verified
image. The RAM hypothesis is placement of the decoded resources, not an
assumed initialized table or a successful parser result. -/
theorem verified {bs : Artifact.Bytes} {b : LinuxSeed.Bundle} (ok : LinuxSeed.verify bs = true)
    (file : LinuxSeed.decode bs = some b) (s : St) (bounded : HostPort.Bounded s.mem)
    (text : At s.mem 300000 (b.resources ++ [0]))
    (empty : ∀ i, 1000 ≤ i → i < 2000 → s.mem i = 0) :
    NamedControl.Admitted source.raw program ∧ LinuxSeed.extract bs 22 = some program.code ∧
    ∃ t, Run B.entry s B.options t [] ∧ Indexed s.mem t := by
  obtain ⟨admitted,code⟩ := verified_code ok
  have resources : b.resources = codes := (LinuxSeed.verified_slots ok file).2.1
  rw [resources] at text
  exact ⟨admitted,code,options s bounded text empty⟩

end FormLang.Stage2.HostedDriver.Table
