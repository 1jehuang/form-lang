import FormLang.Machine.ObjectLayout
import FormLang.Machine.ObjectScan
import FormLang.Machine.ObjectRegOps
import FormLang.Machine.ObjectStackOps

/-! Relative jumps in a generated object. In particular, the next machine
address used in the rel32 calculation is independently recovered by the
fetcher, not supplied by a correctness premise. -/
namespace FormLang.Machine.ObjectRows
open Obj ObjectSpelling ObjectLayout Isa Backend

variable {file : Bytes} {l : Locations} {pre rest : Octets} {n pc : Nat}
  {d : Int} {m : Mode} {i : Instr}

private def code (cond : Bool) (off : Int) : Octets :=
  (if cond then [0x0f,0x84] else [0xe9]) ++ X64.leI off 4

private theorem jump {off : Int} (cond : Bool) (h : X64.fits32 off = true) :
    Reads (code cond off) (if cond then .jz off else .jump off) := by
  cases cond with
  | false =>
    have r := regular (i := .jmp 0) (d := off) True.intro h
    simpa [standard,X64.enc,h,Except.toOption,X64.withRel,ObjectFetch.node,code] using r
  | true =>
    have r := regular (i := .jz 0) (d := off) True.intro h
    simpa [standard,X64.enc,h,Except.toOption,X64.withRel,ObjectFetch.node,code] using r

private theorem edge (cond : Bool) (t : target n pc d = true)
    (b : ∀ j, j ≤ n → l j ≤ 1500000) (k : pc < n)
    (e : file.toList = pre ++ code cond (displacement l pc d) ++ rest)
    (q : l (pc+1) = pre.length + (code cond (displacement l pc d)).length) :
    tailOK file l n pc pre.length cond d = true := by
  have fit : X64.fits32 (displacement l pc d) = true := by
    simp only [target,Bool.and_eq_true,decide_eq_true_eq] at t
    have := b ((pc : Int) + d).toNat (by omega)
    have := b (pc+1) k
    apply (Bool.and_eq_true _ _).mpr
    constructor <;> apply decide_eq_true <;> unfold displacement <;> omega
  have f := ObjectScan.fetch e (jump cond fit)
  rw [← q] at f
  have dest : (l (pc+1) : Int) + displacement l pc d = (l ((pc : Int)+d).toNat : Int) := by
    unfold displacement; omega
  cases cond <;> simp [tailOK,t,f,dest]

private theorem row (e : file.toList = pre ++ linearBytes m i ++ suffix l pc i ++ rest)
    (k : pc < n) (s : l pc = pre.length) (q : l (pc+1) = l pc + size m i)
    (b : ∀ j, j ≤ n → l j ≤ 1500000) (u : usedBy m i = true) (t : control n pc i = true) :
    rowOK file m l n pc i = true := by
  have g : Good (ops m i) := by
    cases m with
    | regs => exact ObjectRegOps.rows u
    | spill => exact ObjectStackOps.rows u
  have scan : Obj.scan file (l pc) (ops m i) = some (pre.length + (linearBytes m i).length) := by
    rw [s]
    exact ObjectScan.scanned (rest := suffix l pc i ++ rest) (by rw [e,List.append_assoc]; rfl) g
  rw [rowOK, u, scan, Bool.true_and]
  have after : l (pc+1) = (pre ++ linearBytes m i).length + (suffix l pc i).length := by
    rw [q,s,List.length_append,suffix_length,size,Nat.add_assoc]
  cases i with
  | basic a => simp [after,suffix]
  | jmp off =>
    have h := edge (pre := pre ++ linearBytes m (.jmp off)) false (d := off) (n := n) t b k e after
    simpa only [List.length_append] using h
  | bz r off =>
    have h := edge (pre := pre ++ linearBytes m (.bz r off)) true (d := off) (n := n) t b k e after
    simpa only [List.length_append] using h

theorem placed {C : List Instr}
    (e : file.toList = pre ++ body m l pc C ++ rest) (s : l pc = pre.length)
    (k : pc + C.length = n) (b : ∀ j, j ≤ n → l j ≤ 1500000)
    (q : ∀ j i, C[j]? = some i → l (pc+j+1) = l (pc+j) + size m i)
    (u : ∀ i ∈ C, usedBy m i = true) (t : branches n pc C = true) :
    rowsOK file m l n pc C = true := by
  induction C generalizing pre pc with
  | nil => rfl
  | cons i is ih =>
    rw [body] at e
    rw [List.length_cons] at k
    obtain ⟨hd,tl⟩ := Bool.and_eq_true _ _ |>.mp (by rw [branches] at t; exact t)
    have adv : l (pc+1) = l pc + size m i := q 0 i (by simp)
    have h : file.toList = pre ++ linearBytes m i ++ suffix l pc i ++ (body m l (pc+1) is ++ rest) := by
      simp only [e,List.append_assoc]
    rw [rowsOK, Bool.and_eq_true]
    refine ⟨row h (by omega) s adv b (u _ (.head _)) hd, ?_⟩
    apply ih (pre := pre ++ linearBytes m i ++ suffix l pc i) _ _ (by omega) _
      (fun j hj => u _ (.tail _ hj)) tl
    · simp only [h,List.append_assoc]
    · rw [adv,s,List.length_append,List.length_append,suffix_length,size,Nat.add_assoc]
    · intro j a hj
      simpa only [Nat.succ_add,Nat.add_succ] using q (j+1) a (by simpa using hj)

end FormLang.Machine.ObjectRows
