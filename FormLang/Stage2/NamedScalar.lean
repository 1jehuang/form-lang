import FormLang.Stage2.NamedScalarRun
import FormLang.Stage2.HostPacking
import FormLang.Stage2.NativeTranslation

/-!
# Named scalar lowering to real wire formats

Programs are resolved `List (Line n)` as in `NamedScalarCore`. `lower_correct`
and `noninterference` concern any admitted program and any initial ISA state.
Here we connect its records to the 8-byte host cells, to the exact decimal
Sys A text and to the existing fetched compiler theorem for **that text**.
This does not prove the named parser, `registers.form` machine execution,
OS I/O, or safety of running the user's output on a finite-word machine.
-/
namespace FormLang.Stage2.NamedScalar
open Isa

variable {n : Nat} {b : Bool} {p : List (Line n)} {code : List Instr}

/-! ## Every register actually used has a physical home -/

private def Valid (bs : List Basic) := ∀ i ∈ bs, NativePass.Admitted (.basic i)

private theorem valid_append (xs ys : List Basic) : Valid (xs ++ ys) ↔ Valid xs ∧ Valid ys :=
  List.forall_mem_append

private theorem valid_one (i : Basic) : Valid [i] ↔ NativePass.Admitted (.basic i) := by
  simp [Valid]

-- If `base = 27` the expression can only be a name. That case returns
-- its declared home, not a reference to the unavailable scratch register.
theorem Expr.admitted (e : Expr n b) (base dest sp : Nat) (start : n ≤ base)
    (space : base + e.need ≤ 27) (target : dest = base ∨ dest ≤ 26) :
    (e.expand base dest sp).src ≤ 26 ∧
      ∀ i ∈ (e.expand base dest sp).code, NativePass.Admitted (.basic i) := by
  change (e.expand base dest sp).src ≤ 26 ∧ Valid (e.expand base dest sp).code
  induction e generalizing base dest sp with
  | reg r =>
    change base + 0 ≤ 27 at space
    exact ⟨show r.val ≤ 26 by omega, by simp [Valid, expand]⟩
  | lit k =>
    change base + 1 ≤ 27 at space
    have hd : dest ≤ 26 := by omega
    exact ⟨hd, (valid_one _).mpr ⟨hd, k.isLt⟩⟩
  | load a ih =>
    simp only [need] at space
    have hd : dest ≤ 26 := by omega
    obtain ⟨src, good⟩ := ih base base (sp+1) start (by omega) (.inl rfl)
    simp only [expand, valid_append, valid_one]
    exact ⟨hd, good, hd, src⟩
  | bin x op y ihx ihy =>
    simp only [need] at space
    have hd : dest ≤ 26 := by omega
    let l := x.expand base base sp
    have next : l.next = base + x.held := x.next_eq _ _ _
    obtain ⟨a, left⟩ := ihx base base sp start (by omega) (.inl rfl)
    obtain ⟨c, right⟩ := ihy l.next l.next sp (by omega) (by omega) (.inl rfl)
    simp only [expand, valid_append, valid_one]
    exact ⟨hd, ⟨left, right⟩, by cases op <;> exact ⟨hd, a, c⟩⟩

theorem Line.admitted (l : Line n) (homes : n ≤ 26) (space : n + l.need ≤ 27) :
    ∀ i ∈ l.expand.code, NativePass.Admitted (.basic i) := by
  change Valid l.expand.code
  cases l with
  | assign d e =>
    simp only [need] at space
    by_cases h : e.held = 0
    · obtain ⟨r, rfl⟩ := e.bare h
      rw [copy]
      apply (valid_append [.li n 0] [.add d.val r.val n]).mpr
      exact ⟨(valid_one _).mpr ⟨homes, by decide⟩, (valid_one _).mpr ⟨by omega, by omega, homes⟩⟩
    · rw [assign_computed d e h]
      exact (e.admitted n d.val 0 (Nat.le_refl _) (by omega) (.inr (by omega))).2
  | store a e =>
    simp only [need] at space
    let x := a.expand n n 0
    have next : x.next = n + a.held := a.next_eq _ _ _
    obtain ⟨left, addr⟩ := a.admitted n n 0 (Nat.le_refl _) (by omega) (.inl rfl)
    obtain ⟨right, value⟩ := e.admitted x.next x.next 0 (by omega) (by omega) (.inl rfl)
    simp only [expand, valid_append, valid_one]
    exact ⟨⟨addr, value⟩, left, right⟩

/-- No virtual register 27, arbitrary jump or oversized literal appears in
these rows. The predicate is that of the production native first pass. -/
theorem record_bounds (ok : lower p = some code) :
    ∀ i ∈ code, ∃ op, i = .basic op ∧ NativePass.Admitted (.basic op) := by
  obtain ⟨_, homes, _, limits, rfl⟩ := lower_iff.mp ok
  intro i hi
  obtain ⟨op, mem, rfl⟩ := List.mem_map.mp hi
  obtain ⟨l, hl, hop⟩ := List.mem_flatMap.mp mem
  exact ⟨op, rfl, l.admitted homes (limits l hl).1 op hop⟩

theorem image_words (ok : lower p = some code) : ∀ w ∈ assemble code, w < 2^64 := by
  intro w hw
  obtain ⟨i, hi, field⟩ := List.mem_flatMap.mp hw
  obtain ⟨op, rfl, admitted⟩ := record_bounds ok i hi
  cases op <;> simp [NativePass.Admitted, NativeCompiler.Supported, encode] at admitted field <;> omega

/-- Fetch the program from the words recovered by 64-bit little-endian
readback. As for `Isa.source_to_binary`, instruction memory is separate. -/
theorem binary (ok : lower p = some code) (s : MSt) (base : Nat) :
    ∃ bytes t, HostPacking.pack 8 (assemble code) = some bytes ∧
      bytes.length = 32 * code.length ∧
      let ws := HostPacking.unpack 8 bytes (4 * code.length)
      decodeAll ws = some code ∧
      StepsF (fetchW (loadImg s.mem base ws) base code.length) 0 s code.length t (cost p) ∧
      Post p s t := by
  have pack : HostPacking.pack 8 (assemble code) = some ((assemble code).flatMap (Backend.Rv64.le · 8)) :=
    HostPacking.pack_exact.mpr ⟨by decide, image_words ok, rfl⟩
  obtain ⟨t, path, result⟩ := lower_correct ok s
  refine ⟨_, t, pack, ?_, ?_⟩
  · rw [HostPacking.pack_length pack, assemble_length]; omega
  · dsimp only
    rw [← assemble_length, HostPacking.unpack_pack pack]
    exact ⟨decode_assemble _, StepsF.of_steps (fetchW_load _ _ _) path, result⟩

/-! ## Exact generated Sys A text (no trailing LF) -/

open Front

private def digits (k : Nat) := (Nat.toDigits 10 k).map Char.toNat

private def row (i : Instr) : List Nat :=
  match encode i with
  | [op, a, b, c] => 10 :: (digits op ++ 32 :: (digits a ++ 32 :: (digits b ++ 32 :: digits c)))
  | _ => []

def sysA (code : List Instr) : List Nat := 65 :: 32 :: (digits code.length ++ code.flatMap row)

private theorem lex_digits (k : Nat) (tail : List Nat) :
    lex (digits k ++ tail) = lexGo tail (some k) := by
  have digit (d : Nat) (small : d < 10) (acc : Option Nat) (cs : List Nat) :
      lexGo (d.digitChar.toNat :: cs) acc = lexGo cs (some (acc.getD 0 * 10 + d)) := by
    have is : isDigit (48+d) = true := by simp [isDigit]; omega
    cases acc <;> simp [Nat.toNat_digitChar_of_lt_ten small, lexGo, is]
  unfold lex digits
  induction k using Nat.strongRecOn generalizing tail with
  | ind k ih =>
    rw [Nat.toDigits_eq_ite (by decide)]
    split
    · rename_i small
      rw [List.map_singleton, List.singleton_append, digit k small]
      simp
    · rw [List.map_append, List.append_assoc, ih (k/10) (by omega), List.map_singleton,
          List.singleton_append, digit _ (Nat.mod_lt _ (by decide)), Option.getD_some]
      rw [show k / 10 * 10 + k % 10 = k by omega]

private theorem lex_rows (code : List Instr) (v : Nat) :
    lexGo (code.flatMap row) (some v) = .num v :: (assemble code).map Tok.num := by
  have newline (x y : Nat) (tail : List Nat) :
      lexGo (10 :: (digits y ++ tail)) (some x) = .num x :: lexGo tail (some y) :=
    congrArg (Tok.num x :: ·) (lex_digits y tail)
  have space (x y : Nat) (tail : List Nat) :
      lexGo (32 :: (digits y ++ tail)) (some x) = .num x :: lexGo tail (some y) :=
    congrArg (Tok.num x :: ·) (lex_digits y tail)
  induction code generalizing v with
  | nil => rfl
  | cons i code ih =>
    obtain ⟨op, a, b, c, encoded⟩ := encode_eq i
    rw [List.flatMap_cons, row, encoded]
    simp only [List.cons_append, List.append_assoc, newline, space, ih]
    change _ = Tok.num v :: (encode i ++ assemble code).map Tok.num
    rw [encoded]; rfl

theorem lex_sysA (code : List Instr) :
    lex (sysA code) = .kw .A :: .num code.length :: (assemble code).map Tok.num := by
  change Tok.kw .A :: lex (digits code.length ++ code.flatMap row) = _
  rw [lex_digits, lex_rows]

/-- The existing Sys parser consumes exactly one canonical assembly node. -/
theorem parse_sysA (code : List Instr) : parse (sysA code) = some (.asm code) := by
  have read (ws : List Nat) : nums ws.length (ws.map Tok.num) = some (ws, []) := by
    induction ws <;> simp [nums, *]
  rw [parse, lex_sysA]
  simp only [List.length_cons, parseN, ← assemble_length, read, decode_assemble, ↓reduceIte]

/-- An exact-fit byte span already implies the `pc < 75536` tests: the
header costs at least three bytes and every record at least eight. -/
theorem pc_bound (fit : (sysA code).length ≤ Resource.maxText) : 10000 + 4 * code.length < 75536 := by
  have minRow (i : Instr) : 8 ≤ (row i).length := by
    have pos (k : Nat) : 0 < (digits k).length := by
      rw [digits, List.length_map]; exact Nat.length_toDigits_pos
    obtain ⟨op, a, b, c, h⟩ := encode_eq i
    simp only [row, h, List.length_cons, List.length_append]
    have := pos op; have := pos a; have := pos b; have := pos c; omega
  have minRows (xs : List Instr) : 8 * xs.length ≤ (xs.flatMap row).length := by
    induction xs with
    | nil => simp
    | cons i xs ih =>
      rw [List.length_cons, List.flatMap_cons, List.length_append]
      have := minRow i; omega
  simp only [sysA, List.length_cons, List.length_append, Resource.maxText] at fit
  have := minRows code
  omega

theorem sysA_words (ok : lower p = some code) (fit : (sysA code).length ≤ Resource.maxText) :
    Validated.WordsFit (sysA code) := by
  intro w hw
  simp [lex_sysA] at hw
  rcases hw with rfl | mem
  · have := pc_bound fit; omega
  · exact image_words ok w mem

private theorem sysA_bytes (code : List Instr) : ∀ c ∈ sysA code, 0 < c ∧ c < 256 := by
  have decimal (v : Nat) : ∀ c ∈ digits v, 0 < c ∧ c < 256 := by
    intro c hc
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
    have h := Char.isDigit_iff_toNat.mp (Nat.isDigit_of_mem_toDigits (by decide) (by decide) hd)
    change 48 ≤ d.toNat ∧ d.toNat ≤ 57 at h
    omega
  rw [sysA, List.forall_mem_cons, List.forall_mem_cons, List.forall_mem_append]
  refine ⟨by decide, by decide, decimal _, ?_⟩
  intro c hc
  obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hc
  obtain ⟨op, a, b, z, encoded⟩ := encode_eq i
  suffices ∀ x ∈ row i, 0 < x ∧ x < 256 from this _ hi
  simp only [row, encoded, List.forall_mem_cons, List.forall_mem_append]
  exact ⟨by decide, decimal _, by decide, decimal _, by decide, decimal _, by decide, decimal _⟩

theorem framed (fit : (sysA code).length ≤ Resource.maxText) :
    ∃ data file, Artifact.codes data = sysA code ∧ Artifact.input data = some file := by
  let data := (sysA code).map Nat.toUInt8
  have codes : Artifact.codes data = sysA code := by
    simp only [Artifact.codes, data, List.map_map]
    refine Eq.trans (b := (sysA code).map id) ?_ ?_
    · apply List.map_congr_left
      intro c hc
      simp only [Function.comp_apply, UInt8.toNat_ofNat', Nat.mod_eq_of_lt (sysA_bytes code c hc).2]
      rfl
    · simp
  refine ⟨data, Artifact.framed data, codes, ?_⟩
  have len : data.length = (sysA code).length := List.length_map _
  apply ite_eq_left
  refine ⟨by rw [len]; simp [sysA], len ▸ fit, ?_⟩
  intro hz
  have zero : 0 ∈ Artifact.codes data := List.mem_map_of_mem (f := UInt8.toNat) hz
  rw [codes] at zero
  exact Nat.lt_irrefl _ (sysA_bytes code _ zero).1

/-! ## Handoff to the existing compiler, without an assumed successful
reference run, register bound or output-size premise for the RV payload. -/

open Backend.Rv64 (lowerA lowerB lowerFrom lowerI reg image elf RSteps fetchR GP_VA)
open NativeBootstrap SelfHost

/-- The fetched Sys compiler reaches its translation entry with this image.
Read its own published cursor, dump the corresponding little-endian bytes,
then run the recovered Form program in an independent application state. -/
theorem sysA_form (ok : lower p = some code) (fit : (sysA code).length ≤ Resource.maxText)
    (compiler s : MSt) (base : Nat) :
    let input := {compiler with mem := loadImg compiler.mem TXT (sysA code ++ [0])}
    ∃ out c t, FetchRun input entryPC out c ∧ out.mem LENW = OUT + 4 * code.length ∧
      let count := out.mem LENW - OUT
      let bytes := Artifact.dump out.mem count
      let ws := HostPacking.unpack 8 bytes count
      bytes.length = 32 * code.length ∧ decodeAll ws = some code ∧
      StepsF (fetchW (loadImg s.mem base ws) base code.length) 0 s code.length t (cost p) ∧
      Post p s t := by
  obtain ⟨_, _, codes, span⟩ := framed fit
  have loaded := (load_text span compiler).2
  rw [codes] at loaded
  obtain ⟨out, c, path, data, stop, _⟩ := accepted loaded (parse_sysA code) (sysA_words ok fit)
  change At out.mem OUT (assemble code) at data
  change out.mem LENW = OUT + (assemble code).length at stop
  obtain ⟨bytes, t, pack, len, app⟩ := binary ok s base
  refine ⟨out, c, t, StepsF.of_steps (fetchW_load _ _ _) path, by rw [stop, assemble_length], ?_⟩
  dsimp only
  rw [stop, Nat.add_sub_cancel_left, Artifact.dump_exact data, ← (HostPacking.pack_exact.mp pack).2.2,
    assemble_length]
  exact ⟨len, app⟩

theorem chunk {b : Basic} (ok : NativePass.Admitted (.basic b)) :
    ∃ xs, lowerB b = .ok xs ∧ xs.length ≤ 8 := by
  cases b with
  | li d k =>
    obtain ⟨hd, hk⟩ := ok
    refine ⟨_, ?_, (NativeConstant.liS_length (5+d) k hk).2⟩
    simp [lowerB, reg, hd, Nat.not_le_of_gt hk, bind, Except.bind, pure, Except.pure]
  | add d a b | sub d a b =>
    obtain ⟨hd, ha, hb⟩ := ok
    simp [lowerB, reg, hd, ha, hb, bind, Except.bind, pure, Except.pure]
  | ld d a | st d a =>
    obtain ⟨hd, ha⟩ := ok
    simp [lowerB, reg, hd, ha, bind, Except.bind, pure, Except.pure]
  | fence => exact ⟨[.sfence], rfl, by decide⟩
  | ldw | stw => contradiction

theorem native_bound (ok : lower p = some code) :
    ∃ xs, lowerA code = .ok xs ∧ xs.length ≤ 8 * code.length + 1 := by
  suffices ∀ k (tail : List Instr), (∀ i ∈ tail, i ∈ code) →
      ∃ xs, lowerFrom code k tail = .ok xs ∧ xs.length ≤ 8 * tail.length + 1 from
    this 0 code (fun _ h => h)
  intro k tail
  induction tail generalizing k with
  | nil => exact fun _ => ⟨[.ecall], rfl, by decide⟩
  | cons i tail ih =>
    intro all
    rw [List.forall_mem_cons] at all
    obtain ⟨b, rfl, valid⟩ := record_bounds ok i all.1
    obtain ⟨xs, head, width⟩ := chunk valid
    obtain ⟨ys, rest, bound⟩ := ih (k+1) all.2
    change lowerI code k (.basic b) = _ at head
    refine ⟨xs ++ ys, ?_, by rw [List.length_append, List.length_cons]; omega⟩
    simp [lowerFrom, head, rest, bind, Except.bind, pure, Except.pure]

/-- Given just the named lowering and the assembler's 131072-character
output limit, the decoded native **Sys compiler** reads the resulting A
text and emits the ordered RV64 expansions of precisely these records.
This concerns the compiler run, not execution of the generated application. -/
theorem sysA_faithful (ok : lower p = some code) (fit : (sysA code).length ≤ Resource.maxText) :
    ∃ img P k v, image seedCode = .ok img ∧ decodePayload (elf img).data.toList = some P ∧
      RSteps P 0 (initialTarget (sysA code)) 5554 v k ∧ fetchR P 5554 = some .ecall ∧
      let bytes := output (targetMemory GP_VA v)
      FaithfulTranslation code bytes ∧ Commit (targetMemory GP_VA v) (sysA code).length bytes := by
  obtain ⟨data, file, codes, span⟩ := framed fit
  obtain ⟨xs, native, width⟩ := native_bound ok
  have size : xs.length * 4 ≤ 0xec000 := by have := pc_bound fit; omega
  have parsed : parse (Artifact.codes data) = some (.asm code) := by rw [codes, parse_sysA]
  have words : Validated.WordsFit (Artifact.codes data) := by rw [codes]; exact sysA_words ok fit
  have result := compile_faithful (xs := xs) span parsed words native size
  have len : data.length = (sysA code).length := by rw [← codes, Artifact.codes, List.length_map]
  rw [codes, len] at result
  exact result

/-! ## Live-image regressions

The following little-endian u64 rows were also compared against
`./form --kind form`. These checks pin the model to observed outputs,
not a general proof about parsing the named source.

```
registers x y
x = [x + [y-1]] - 2 + x
[x+[4]] = [x] + [y+7]
x=x
```
-/
example : (lower ([
    .assign 0 (.bin (.bin (.load (.bin (.reg 0) .add (.load (.bin (.reg 1) .sub (.lit 1)))))
      .sub (.lit 2)) .add (.reg 0)),
    .store (.bin (.reg 0) .add (.load (.lit 4)))
      (.bin (.load (.reg 0)) .add (.load (.bin (.reg 1) .add (.lit 7)))),
    .assign 0 (.reg 0)] : List (Line 2))).map assemble = some [
      0,2,1,0,  2,2,1,2,  3,2,2,0,  1,2,0,2,  3,2,2,0,  0,3,2,0,  2,2,2,3,  1,0,2,0,
      0,2,4,0,  3,2,2,0,  1,2,0,2,  3,3,0,0,  0,4,7,0,  1,4,1,4,  3,4,4,0,  1,3,3,4,  4,2,3,0,
      0,2,0,0,  1,0,0,2] := by rfl

-- `[r0+1] = 2` needs two live unnamed slots, even with a single RHS atom.
example : (lower ([.store (.bin (.reg 0) .add (.lit 1)) (.lit 2)] : List (Line 25))).map assemble =
    some [0,25,1,0,  1,25,0,25,  0,26,2,0,  4,25,26,0] := by rfl

example : lower ([.store (.bin (.reg 0) .add (.lit 1)) (.lit 2)] : List (Line 26)) = none := by rfl

end FormLang.Stage2.NamedScalar
