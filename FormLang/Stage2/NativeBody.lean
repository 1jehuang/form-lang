import FormLang.Stage2.NativeFrontend
import FormLang.Stage2.NativeElfProof
import FormLang.Stage2.NativeRelocProof

/-! Linking the production native translation body. The first pass uses a far
exit, so a big-step proof for every source substatement is not appropriate.
We link at the boundaries of complete passes instead. -/
namespace FormLang.Stage2.NativeBootstrap
open Isa SelfHost SelfHost.Stage1 Backend.Rv64

def save (s : MSt) := execB (.st 1 21) (execB (.li 1 (IN-1)) s)

theorem save_input {p s} (ready : Ready p s) :
    At (save s).mem OUT (assemble (compile p)) ∧
      (save s).mem (OUT-1) = OUT + 4*(compile p).length := by
  refine ⟨At_upd_out ready.1 (.inl (by decide : IN-1 < OUT)), ?_⟩
  have h := ready.2.1
  rw [assemble_length] at h
  change upd s.mem (IN-1) (s.regs 21) (OUT-1) = _
  rw [upd,ite_eq_right (by decide : OUT-1 ≠ IN-1)]
  exact h

def nextBase (a : Sys.Sys Unit) (n : Nat) := (a ⟨n,.skip⟩).2.next

def blockStmt (pass reloc pack : Sys.Sys Unit) :=
  let n := nextBase pass 16
  let m := nextBase reloc n
  Stmt.seq (.basic (.li 1 (IN-1))) <| .seq (.basic (.st 1 21)) <|
    .seq (Sys.gen pass) <|
    .ifz 12 (.seq (Sys.gen reloc n) (.ifz 12 (Sys.gen pack m) .skip)) .skip

private theorem blocks (pass reloc pack : Sys.Sys Unit) :
    Sys.gen (SysCodegen.thenBlock (Sys.setImm (Sys.arg 1) (IN-1)) <|
      SysCodegen.thenBlock (Sys.store (Sys.arg 1) (Sys.arg 21)) <|
      SysCodegen.thenBlock pass <| Sys.ifZero (Sys.arg 12)
        (SysCodegen.thenBlock reloc (Sys.ifZero (Sys.arg 12) pack (Sys.emit .skip))) (Sys.emit .skip)) =
      blockStmt pass reloc pack := rfl

theorem body_eq : body = blockStmt (NativePass.pass NativeLiteral.emit)
    NativeBranch.codegen NativeElf.package :=
  blocks (NativePass.pass NativeLiteral.emit) NativeBranch.codegen NativeElf.package

/-- `asm` here packages a complete linked run, not an assumption about any
jump within the pass. Its compiled image is definitionally unchanged. -/
private theorem link (pass reloc pack : Sys.Sys Unit) {s a b t : MSt} {x y z : Cost Res}
    (first : let d := compile (Sys.gen pass)
             Steps d 0 (save s) d.length a x)
    (ha : a.regs 12 = 0)
    (second : Eval (Sys.gen reloc (nextBase pass 16)) a b y)
    (hb : b.regs 12 = 0)
    (last : let d := compile (Sys.gen pack (nextBase reloc (nextBase pass 16)))
           Steps d 0 b d.length t z) :
    let d := compile (blockStmt pass reloc pack)
    ∃ c, Steps d 0 s d.length t c := by
  let n := nextBase pass 16
  let m := nextBase reloc n
  let code := Stmt.seq (.basic (.li 1 (IN-1))) <| .seq (.basic (.st 1 21)) <|
    .seq (.asm (compile (Sys.gen pass))) <|
    .ifz 12 (.seq (Sys.gen reloc n) (.ifz 12 (.asm (compile (Sys.gen pack m))) .skip)) .skip
  have run : ∃ c, Eval code s t c :=
    ⟨_,.seq .basic (.seq .basic (.seq (.asm first) (.ifz_z ha
      (.seq second (.ifz_z hb (.asm last))))))⟩
  obtain ⟨_,ev⟩ := run
  have eq : compile (blockStmt pass reloc pack) = compile code := by rfl
  dsimp only
  rw [eq]
  exact ⟨_,compile_run ev⟩

private theorem checkRecord {C k i xs} (ok : lowerI C k i = .ok xs) :
    NativePass.Admitted i ∧ 0 < xs.length := by
  have width := lowerI_len ok
  cases i with
  | bz | jmp => rw [width]; exact ⟨trivial,Nat.zero_lt_one⟩
  | basic b =>
    change lowerB b = .ok xs at ok
    cases b with
    | li =>
      obtain ⟨d,n,rfl⟩ := lowerB_li ok
      exact ⟨⟨d,n⟩,liS_len_pos _ _ _ (by decide)⟩
    | add =>
      obtain ⟨d,a,b,rfl⟩ := lowerB_add ok
      exact ⟨⟨d,a,b⟩,by simp⟩
    | sub =>
      obtain ⟨d,a,b,rfl⟩ := lowerB_sub ok
      exact ⟨⟨d,a,b⟩,by simp⟩
    | ld =>
      obtain ⟨d,a,rfl⟩ := lowerB_ld ok
      exact ⟨⟨d,a⟩,by simp⟩
    | st =>
      obtain ⟨a,b,rfl⟩ := lowerB_st ok
      exact ⟨⟨a,b⟩,by simp⟩
    | fence => cases ok; exact ⟨trivial,Nat.zero_lt_one⟩
    | ldw | stw => cases ok

/-- Every lowered record occupies at least one word. The trailing ECALL
makes the inequality strict even for an empty input. -/
theorem admission {C k rest xs} (ok : lowerFrom C k rest = .ok xs) :
    (∀ i ∈ rest, NativePass.Admitted i) ∧ rest.length < xs.length := by
  induction rest generalizing k xs with
  | nil => simp [lowerFrom] at ok; subst xs; simp
  | cons i tail ih =>
    simp only [lowerFrom,bind,Except.bind] at ok
    split at ok; · cases ok
    rename_i chunk h
    split at ok; · cases ok
    rename_i more hmore
    simp only [pure,Except.pure,Except.ok.injEq] at ok
    obtain ⟨head,pos⟩ := checkRecord h
    obtain ⟨all,lt⟩ := ih hmore
    rw [List.forall_mem_cons,← ok,List.length_cons,List.length_append]
    exact ⟨⟨head,all⟩,by omega⟩

theorem ordinary {C : List Instr} (h : ∀ i ∈ C, NativePass.Admitted i) :
    usesZeroTemp C = false := by
  unfold usesZeroTemp
  apply Bool.eq_false_iff.mpr
  intro bad
  obtain ⟨i,hi,test⟩ := List.any_eq_true.mp bad
  have valid := h i hi
  split at test
  · change 27 ≤ 26 ∧ _ at valid; omega
  · contradiction

/-- Read the exclusive publication cursor from memory, followed by the exact
little-endian bytes of the ELF, including its boot segment and ECALL. -/
def Published (xs : List RInstr) (t : MSt) : Prop :=
  t.mem (NativeElf.base-1) = NativeElf.payload + xs.length ∧
  words32 ((List.range (t.mem (NativeElf.base-1) - NativeElf.base)).map
    fun i => t.mem (NativeElf.base+i)) =
      (elf (NativeElf.bootImage (xs.map RInstr.encode))).data.toList

private theorem publish {xs : List RInstr} {s : MSt} (alloc : Nat)
    (size : xs.length * 4 ≤ 0xec000) (pos : 0 < xs.length)
    (input : At s.mem NativePass.payload (xs.map RInstr.encode))
    (cursor : s.regs 2 = NativePass.payload + (xs.map RInstr.encode).length) :
    let d := compile (Sys.gen NativeElf.package alloc)
    ∃ t c, Steps d 0 s d.length t c ∧ Published xs t := by
  rw [payload_layout.2.1] at input cursor
  obtain ⟨t,c,run,_,endp,bytes⟩ := NativeElf.package_elf s alloc _ cursor
    (by rw [List.length_map]; exact pos)
    (by rw [List.length_map]; unfold NativeElf.maxWords; omega) input
  exact ⟨t,c,run,by rw [endp,cursor,List.length_map],by rw [endp]; exact bytes⟩

/-- Retain the actual package execution and its input for publication checks. -/
def PackageRun (xs : List RInstr) (t : MSt) :=
  ∃ s : MSt, ∃ alloc c, s.regs 2 = NativeElf.payload + (xs.map RInstr.encode).length ∧
    0 < (xs.map RInstr.encode).length ∧ (xs.map RInstr.encode).length ≤ NativeElf.maxWords ∧
    At s.mem NativeElf.payload (xs.map RInstr.encode) ∧
    let code := compile (Sys.gen NativeElf.package alloc)
    Steps code 0 s code.length t c

/-- The final image retains the ISA cursor and records and the first pass's
absolute slot addresses, including the address of the terminal ECALL. -/
structure Recorded (C : List Instr) (m : Nat → Nat) : Prop where
  cursor : m LENW = OUT + 4*C.length
  words : At m OUT (assemble C)
  fits : C.length ≤ NativePass.maxRecords
  layout : ∀ k, k ≤ C.length → m (NativePass.table + k) = NativePass.payload + start C k

theorem Recorded.table_lt_elf {C m} (h : Recorded C m) :
    NativePass.table + C.length < NativeElf.base - 1 :=
  Nat.lt_of_le_of_lt (Nat.add_le_add_left h.fits _) NativePass.layout.2.1

theorem Recorded.transfer {C m v} (h : Recorded C m)
    (same : ∀ i, LENW ≤ i → i ≤ NativePass.table + C.length → v i = m i) : Recorded C v := by
  have lo : LENW ≤ OUT := by decide
  have cap := NativePass.layout.1
  refine ⟨(same LENW (Nat.le_refl _) (by omega)).trans h.cursor, ?_, h.fits, ?_⟩
  · intro i hi
    have room := h.fits
    have word := h.words i hi
    rw [assemble_length] at hi
    exact (same _ (by omega) (by omega)).trans word
  · intro k hk
    exact (same _ (by omega) (Nat.add_le_add_left hk _)).trans (h.layout k hk)

/-- The native passes retain the original Form ISA even after the compiler
has installed the complete ELF in the other buffer. -/
theorem body_recorded {p : Stmt} {xs : List RInstr} (ok : lowerA (compile p) = .ok xs)
    (size : xs.length * 4 ≤ 0xec000) (s : MSt) (ready : Ready p s) :
    ∃ t c, Steps (compile body) 0 s (compile body).length t c ∧ Published xs t ∧
      Recorded (compile p) t.mem ∧ PackageRun xs t := by
  obtain ⟨valid,lt⟩ := admission (C := compile p) (k := 0) (rest := compile p) ok
  have fits : (compile p).length ≤ NativePass.maxRecords := by unfold NativePass.maxRecords; omega
  have normal := ordinary valid
  have words : Reloc.words (compile p) = .ok (xs.map RInstr.encode) := by
    rw [Reloc.words_eq,lower,lowerProgram,ite_eq_right (by simp [normal]),ok]; rfl
  obtain ⟨input,len⟩ := save_input ready
  obtain ⟨a,_,first,prepared,mem⟩ := NativePass.pass_correct _ valid fits (save s) input len
  let pass := NativePass.pass NativeLiteral.emit
  let n := nextBase pass 16
  obtain ⟨b,_,second,image,cursor,flag,_,_,_,frame⟩ := NativeReloc.codegen_run n prepared fits normal words
  obtain ⟨t,_,last,out⟩ := publish (nextBase NativeBranch.codegen n) size (by omega) image cursor
  obtain ⟨c,run⟩ := link pass NativeBranch.codegen NativeElf.package first prepared.status second flag last
  rw [body_eq]
  refine ⟨t,c,run,out,?_,?_⟩
  · obtain ⟨u,_,pkg,_,keep⟩ := NativeElf.package_bounds b (nextBase NativeBranch.codegen n)
    have same := (Steps.det (fetch_end _) pkg last).1
    subst u
    rw [payload_layout.2.1,List.length_map] at cursor
    have valid : NativeElf.payload < b.regs 2 ∧ b.regs 2 ≤ NativeElf.payload + NativeElf.maxWords := by
      unfold NativeElf.maxWords; omega
    rw [ite_eq_left valid] at keep
    have saved : Recorded (compile p) a.mem := ⟨by
      rw [mem,NativePass.image_frame _ _ _ _ _ (.inl (by decide)) (.inl (by decide))]
      exact len, prepared.input, fits, prepared.lookup⟩
    apply saved.transfer
    intro i _ hi
    have top := Nat.lt_of_le_of_lt hi saved.table_lt_elf
    have sep : NativeElf.base - 1 < NativePass.payload := by decide
    rw [keep.2 i (.inl top), frame _ (.inl (Nat.lt_trans top sep))]
  · rw [payload_layout.2.1] at cursor image
    exact ⟨b,_,_,cursor,by rw [List.length_map]; omega,
      by rw [List.length_map]; unfold NativeElf.maxWords; omega,image,last⟩

theorem body_transport {p : Stmt} {xs : List RInstr} (ok : lowerA (compile p) = .ok xs)
    (size : xs.length * 4 ≤ 0xec000) (s : MSt) (ready : Ready p s) :
    ∃ t c, Steps (compile body) 0 s (compile body).length t c ∧ Published xs t ∧
      t.mem LENW = OUT + 4*(compile p).length ∧ PackageRun xs t := by
  obtain ⟨t,c,run,out,h,pkg⟩ := body_recorded ok size s ready
  exact ⟨t,c,run,out,h.cursor,pkg⟩

/-- On successful ordinary lowering, the byte bound alone suffices for the
record table, relocation pass, and ELF writer, even with dirty initial RAM. -/
theorem body_run {p : Stmt} {xs : List RInstr} (ok : lowerA (compile p) = .ok xs)
    (size : xs.length * 4 ≤ 0xec000) (s : MSt) (ready : Ready p s) :
    ∃ t c, Steps (compile body) 0 s (compile body).length t c ∧ Published xs t := by
  obtain ⟨t,c,run,out,_⟩ := body_transport ok size s ready
  exact ⟨t,c,run,out⟩

end FormLang.Stage2.NativeBootstrap
