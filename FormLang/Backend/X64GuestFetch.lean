import FormLang.Backend.X64GuestRetAccess

/-! Instruction fetch for the linked `form_invoke`, from the first push through
RET. This relates the encoder, ELF bytes and checked image walks. It does not
model the processor's instruction cache or execution of the loader. -/
namespace FormLang.Backend.X64.Guest.Fetch
open Isa Sys KBootPages Architecture Invoke

set_option maxRecDepth 4096

def rip (p : Int) := 0x200050 + bpos program p.toNat
def offset (p : Int) := 0x19050 + bpos program p.toNat
def slice (b : ByteArray) (p : Int) (n : Nat) :=
  (b.extract (offset p) (offset p + n)).data.toList

/-- Decode from just this instruction, without relying on any trailing bytes. -/
structure Instruction (b : ByteArray) (t : Tenant) (p : Int) (i : XInstr) : Prop where
  fetch : fetchX program p = some i
  size : 0 < blen i ∧ (slice b p (blen i)).length = blen i
  bounds : 0x200050 ≤ rip p ∧ rip p + blen i ≤ 0x200000 + 0x1c2
  file : offset p = 0x19000 + (rip p - 0x200000)
  encoded : enc (relAt program p.toNat i) i = .ok (slice b p (blen i))
  decoded : ∀ tail, dec ((slice b p (blen i)).map UInt8.toNat ++ tail) =
    some (withRel (relAt program p.toNat i) i, blen i)
  rx : ∀ j < blen i, ∀ k a, Walk b (jobCR3 b t / 4096) k (rip p + j) a ↔
    k ≠ .write ∧ a = rip p + j

private theorem ok : ∀ i ∈ program, XOk i := by
  intro i hi
  rcases List.mem_append.mp hi with h | h
  · exact (show ∀ x ∈ pro 0, XOk x by simp [pro, saved, XOk, GP, W64]) i h
  · exact lowerFrom_xok code (suffix ++ [XInstr.ret])
      (by simp [suffix, results, epi, saved, XOk]) code 0 body lower_ok i h

private theorem length_bytes : Invoke.expected.length = 370 := by decide

private theorem subrange {b : ByteArray} (h : PairedImage.accept b) {p : Int} {bs post : List UInt8}
    (split : Invoke.expected.drop (bpos program p.toNat) = bs ++ post) (pos : 0 < bs.length) :
    rip p + bs.length ≤ 0x200000 + 0x1c2 ∧ slice b p bs.length = bs := by
  have len := congrArg List.length split
  rw [List.length_drop,length_bytes,List.length_append] at len
  refine ⟨by unfold rip; omega,?_⟩
  unfold slice offset
  rw [Nat.add_assoc, ← Nat.min_eq_left (show 0x19050 + (bpos program p.toNat + bs.length) ≤
    0x19050 + 370 by omega), ← ByteArray.extract_extract,(PairedService.linked h).1,
    ByteArray.data_extract,Array.toList_extract,List.extract_eq_take_drop]
  simp only [Nat.add_sub_cancel_left,split,List.take_left]

theorem instruction {b p i} (h : PairedImage.accept b) (t : Tenant)
    (f : fetchX program p = some i) : Instruction b t p i := by
  have g := f
  unfold fetchX at g
  split at g <;> try contradiction
  obtain ⟨lt,eq⟩ := List.getElem?_eq_some_iff.mp g
  have valid := ok i (List.mem_of_getElem? g)
  obtain ⟨_,bs,post,split,e⟩ := (encFrom_spec program program 0 _ encoded).2 p.toNat lt
  simp only [Nat.zero_add,eq] at e
  have d := enc_dec valid e
  have pos : 0 < bs.length := by
    cases bs with
    | nil => have bad := d []; contradiction
    | cons => simp
  obtain ⟨hi,bytes⟩ := subrange (p := p) h split pos
  have pages := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1
  rw [← enc_len e] at hi bytes pos
  refine ⟨f,⟨pos,by rw [bytes,enc_len e]⟩,⟨by unfold rip; omega,hi⟩,
    by unfold rip offset; omega,by rw [bytes]; exact e,by rw [bytes,enc_len e]; exact d,?_⟩
  intro j hj k a
  have lo : 0x200050 ≤ rip p := Nat.le_add_right ..
  exact RetAccess.text_walk pages t k (by omega) (by omega) a

/-- The general encoder permits a target one past the end. Rule that out
here, and also check that any non-RET has room to fall through. -/
private def inside (p : Int) (n : Nat) : XInstr → Bool
  | .ret => true
  | .jz o | .jmp o => decide (p + 1 < n ∧ p + o < n)
  | _ => decide (p + 1 < n)

set_option maxHeartbeats 1000000 in
private theorem closed : program.zipIdx.all (fun z => inside z.2 program.length z.1) := by decide

private theorem site {p i} (f : fetchX program p = some i) :
    0 ≤ p ∧ inside p program.length i ∧
    bpos program (p.toNat+1) = bpos program p.toNat + blen i ∧
    ∀ o, i = .jz o ∨ i = .jmp o → 0 ≤ p + o ∧
      (rip p : Int) + blen i + relAt program p.toNat i = rip (p+o) := by
  unfold fetchX at f
  split at f <;> try contradiction
  rename_i hp
  have m : (i,p.toNat) ∈ program.zipIdx :=
    List.mem_of_getElem? (i := p.toNat) (by simp [List.getElem?_zipIdx,f])
  have check := List.all_eq_true.mp closed _ m
  refine ⟨hp,by simpa only [Int.toNat_of_nonneg hp] using check,?_,?_⟩
  · simp [bpos,List.take_add_one,f]
  intro o ho
  obtain ⟨lt,eq⟩ := List.getElem?_eq_some_iff.mp f
  have target := (decoded.2 p.toNat lt).2
  rw [eq,Int.toNat_of_nonneg hp] at target
  obtain ⟨lo,_,addr⟩ := target o ho
  have sz : bpos program (p.toNat+1) = bpos program p.toNat + blen i := by
    simp [bpos,List.take_add_one,f]
  unfold rip
  exact ⟨lo,by omega⟩

private theorem exists_fetch {p : Int} (lo : 0 ≤ p) (hi : p < program.length) :
    ∃ i, fetchX program p = some i := by
  refine ⟨program[p.toNat]'(by omega),?_⟩
  rw [fetchX,ite_eq_left lo,List.getElem?_eq_getElem (by omega)]

/-- Even an untaken branch's signed displacement lands on the first byte
of a complete RX instruction, including the loop back edge. -/
theorem branch {b t p i o} (h : PairedImage.accept b) (c : Instruction b t p i)
    (br : i = .jz o ∨ i = .jmp o) :
    (rip p : Int) + blen i + relAt program p.toNat i = rip (p+o) ∧
    ∃ j, Instruction b t (p+o) j := by
  obtain ⟨_,check,_,target⟩ := site c.fetch
  obtain ⟨lo,eq⟩ := target o br
  have hi : p + o < program.length := by
    rcases br with rfl | rfl <;> simp [inside] at check <;> exact check.2
  obtain ⟨j,f⟩ := exists_fetch lo hi
  exact ⟨eq,j,instruction h t f⟩

/-- Byte control flow takes the *decoded* displacement relative to the end
of the instruction. RET has no internal successor in `XSteps`. -/
def byteNext (endPC : Int) (x : XSt) : XInstr → Option Int
  | .ret => none
  | .jz d => some (if x.zf then endPC + d else endPC)
  | .jmp d => some (endPC + d)
  | _ => some endPC

theorem successor {b t p i x q} (h : PairedImage.accept b) (c : Instruction b t p i)
    (a : next i p x = some q) :
    byteNext ((rip p : Int) + blen i) x (withRel (relAt program p.toNat i) i) = some (rip q : Int) ∧
    ∃ j, Instruction b t q j := by
  obtain ⟨lo,check,sz,_⟩ := site c.fetch
  have fall (lt : p + 1 < program.length) :
      (rip p : Int) + blen i = rip (p+1) ∧ ∃ j, Instruction b t (p+1) j := by
    obtain ⟨j,f⟩ := exists_fetch (by omega) lt
    refine ⟨?_,j,instruction h t f⟩
    unfold rip
    rw [show (p+1).toNat = p.toNat+1 by omega,sz]
    omega
  cases i <;> simp only [next,Option.some.injEq,reduceCtorEq] at a
  case jmp =>
    subst q
    simpa only [withRel,byteNext,Option.some.injEq] using branch h c (Or.inr rfl)
  case jz =>
    subst q
    simp only [withRel,byteNext,Option.some.injEq]
    split
    · exact branch h c (Or.inl rfl)
    · exact fall (by simp [inside] at check; exact check.1)
  all_goals
    subst q
    simp only [withRel,byteNext,Option.some.injEq]
    exact fall (by simpa [inside] using check)

private theorem follow {b t p x q y n} (h : PairedImage.accept b)
    (run : XSteps program p x q y n) (start : ∃ i, Instruction b t p i) :
    ∃ i, Instruction b t q i := by
  induction run with
  | refl => exact start
  | step f a _ ih => exact ih (successor h (instruction h t f) a).2

/-- Does not require termination, a bound on the input, or even a well-formed
entry state. The final RET itself is covered, not its external destination. -/
theorem every_prefix {b x p y n} (h : PairedImage.accept b) (t : Tenant)
    (run : XSteps program 0 x p y n) : ∃ i, Instruction b t p i :=
  follow h run ⟨.push 3,instruction h t rfl⟩

private theorem replaceRet {core tail : List XInstr} {p x q y n}
    (run : XSteps (core ++ [.ret]) p x q y n) : XSteps (core ++ tail) p x q y n := by
  induction run with
  | refl => exact .refl
  | @step p x i _ _ _ _ f a _ ih =>
    refine .step ?_ a ih
    unfold fetchX at f ⊢
    split at f <;> try contradiction
    rename_i hp
    rw [ite_eq_left hp]
    by_cases lt : p.toNat < core.length
    · rw [List.getElem?_append_left lt] at f ⊢; exact f
    rw [List.getElem?_append_right (by omega)] at f
    cases e : p.toNat - core.length with
    | zero => simp [e] at f; subst i; contradiction
    | succ => simp [e] at f

/-- A standalone body prefix shifts past seven prologue instructions. At
`Low.stop` the synthetic RET is replaced by the first result move. -/
theorem body_prefix {b x p y n} (h : PairedImage.accept b) (t : Tenant)
    (run : XSteps guestProgram 0 x p y n) : ∃ i, Instruction b t (7+p) i := by
  have mid : XSteps program 7 x (7+p) y n :=
    (replaceRet (core := guestProgram.dropLast) (tail := suffix ++ [XInstr.ret]) run).shift (pro 0)
  exact follow h mid ⟨.movI 0 1,instruction h t rfl⟩

theorem body_exit {b} (h : PairedImage.accept b) (t : Tenant) :
    Instruction b t (7+Low.stop) (.movR 0 8) := instruction h t rfl

/-- The shim's checked CALL ends at 0x200039 and enters instruction zero. -/
theorem entry {b} (h : PairedImage.accept b) (shim : Shim.check b) (t : Tenant) :
    Shim.fetch (Shim.region b) 0x200034 = some (.call 23,5) ∧
    0x200034 + 5 + 23 = rip 0 ∧ Instruction b t 0 (.push 3) :=
  ⟨(Shim.targets shim).2.2.2,rfl,instruction h t rfl⟩

/-- Byte by byte, the file index is that of the checked RX PT_LOAD, and the
same virtual and physical address is used by the tenant's image walk. -/
theorem Instruction.byte {b t p i} (c : Instruction b t p i) {j} (hj : j < blen i) :
    b[0x19000 + (rip p + j - 0x200000)]? =
      some ((slice b p (blen i))[j]'(by rw [c.size.2]; exact hj)) ∧
    ∀ k a, Walk b (jobCR3 b t / 4096) k (rip p+j) a ↔ k ≠ .write ∧ a = rip p+j := by
  refine ⟨?_,c.rx j hj⟩
  have lo := c.bounds.1
  have eq := c.file
  rw [show 0x19000 + (rip p + j - 0x200000) = offset p + j by omega]
  have bound : j < (b.extract (offset p) (offset p + blen i)).size := by
    have len := c.size.2
    simp only [slice,Array.length_toList] at len
    exact Nat.lt_of_lt_of_eq hj len.symm
  rw [getElem?_pos b _ (ByteArray.getElem_extract_aux bound),← ByteArray.getElem_extract bound]
  rfl

theorem Instruction.elf {b t p i} (c : Instruction b t p i) (env : Receipt.accept b) :
    (((b.extract 52 (52+160)).data.toList.drop 96).take 32 =
      [1,0,0,0, 0,0x90,1,0, 0,0,0x20,0, 0,0,0x20,0,
       0xc2,1,0,0, 0xc2,1,0,0, 5,0,0,0, 0,0x10,0,0]) ∧
    0x19050 ≤ offset p ∧ offset p + blen i ≤ 0x19000 + 0x1c2 := by
  have member : (52,Receipt.spans[2].2) ∈ Receipt.spans :=
    List.getElem_mem (l := Receipt.spans) (n := 2) (by decide)
  have eq := Receipt.linked env member
  change b.extract 52 (52+160) = _ at eq
  rw [eq]
  have := c.file
  have := c.bounds
  exact ⟨rfl,by omega⟩

end FormLang.Backend.X64.Guest.Fetch
