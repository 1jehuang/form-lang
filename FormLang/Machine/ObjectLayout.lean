import FormLang.Machine.ObjectSpelling

/-! The scalar object writer: a first pass computes row starts, including
one end marker. In the second pass each branch encodes a signed displacement
from its *next* machine address. Both the branch target and the end marker
are allowed to be the first byte of the epilogue. -/
namespace FormLang.Machine.ObjectLayout
open Obj ObjectSpelling Isa Backend

def control (n pc : Nat) : Instr → Bool
  | .basic _ => true
  | .bz _ d | .jmp d => target n pc d

def branches (n pc : Nat) : List Instr → Bool
  | [] => true
  | i::is => control n pc i && branches n (pc+1) is

def width : Instr → Nat
  | .basic _ => 0
  | .bz _ _ => 6
  | .jmp _ => 5

def linearBytes (m : Mode) (i : Instr) := (ops m i).flatMap op

def size (m : Mode) (i : Instr) := (linearBytes m i).length + width i

def total (m : Mode) (C : List Instr) := (C.map (size m)).sum

def points (m : Mode) (start : Nat) : List Instr → List Nat
  | [] => [start]
  | i::is => start :: points m (start + size m i) is

def labels (m : Mode) (start : Nat) (C : List Instr) (last : Nat) : Locations :=
  let a := (points m start C).toArray
  fun j => a[j]?.getD last

def displacement (l : Locations) (pc : Nat) (d : Int) :=
  (l ((pc : Int) + d).toNat : Int) - (l (pc+1) : Int)

def suffix (l : Locations) (pc : Nat) : Instr → Octets
  | .basic _ => []
  | .bz _ d => [0x0f,0x84] ++ X64.leI (displacement l pc d) 4
  | .jmp d => [0xe9] ++ X64.leI (displacement l pc d) 4

def body (m : Mode) (l : Locations) (pc : Nat) : List Instr → Octets
  | [] => []
  | i::is => linearBytes m i ++ suffix l pc i ++ body m l (pc+1) is

def header (entry : List Uop) := entry.flatMap op

def trailer (m : Mode) (o : Result) := (epilogue m o).flatMap op ++ [0xc3]

def address (m : Mode) (C : List Instr) (entry : List Uop) (o : Result) :=
  let base := (header entry).length
  labels m base C (base + total m C + (trailer m o).length)

def text (m : Mode) (C : List Instr) (entry : List Uop) (o : Result) : Bytes :=
  (header entry ++ body m (address m C entry o) 0 C ++ trailer m o).toArray

variable {m : Mode} {l : Locations} {pc : Nat} {C : List Instr}

@[simp] theorem suffix_length (l : Locations) (pc : Nat) (i : Instr) :
    (suffix l pc i).length = width i := by
  cases i <;> simp [suffix,width,X64.leI,X64.le_len]

theorem body_length : (body m l pc C).length = total m C := by
  induction C generalizing pc with
  | nil => rfl
  | cons i is ih => simp [body, ih, total, size,Nat.add_assoc]

theorem text_size (entry o) : (text m C entry o).size =
    (header entry).length + total m C + (trailer m o).length := by
  simp [text,body_length,Nat.add_assoc]

private theorem tail (s z j) (i : Instr) (is : List Instr) :
    labels m s (i::is) z (j+1) = labels m (s + size m i) is z j := by
  simp [labels,points]

@[simp] theorem start (m s C z) : labels m s C z 0 = s := by
  cases C <;> simp [labels,points]

theorem bound (s z) {j : Nat} (hj : j ≤ C.length) : labels m s C z j ≤ s + total m C := by
  induction C generalizing s j with
  | nil => cases j <;> simp_all [total]
  | cons i is ih =>
    cases j with
    | zero => rw [start]; omega
    | succ j =>
      rw [tail]
      simpa [total,Nat.add_assoc] using ih (s + size m i) (Nat.le_of_succ_le_succ hj)

theorem finish (s z) : labels m s C z C.length = s + total m C := by
  induction C generalizing s with
  | nil => simp [total]
  | cons i is ih => rw [List.length_cons,tail,ih]; simp [total,Nat.add_assoc]

theorem outside (s z) {j} (hj : C.length < j) : labels m s C z j = z := by
  induction C generalizing s j with
  | nil => cases j <;> simp_all [labels,points]
  | cons i is ih =>
    cases j with
    | zero => omega
    | succ j => rw [tail]; exact ih _ (Nat.lt_of_succ_lt_succ hj)

theorem next (s z) {j i} (e : C[j]? = some i) :
    labels m s C z (j+1) = labels m s C z j + size m i := by
  induction C generalizing s j with
  | nil => simp at e
  | cons b bs ih =>
    cases j with
    | zero => simp at e; subst b; rw [tail,start,start]
    | succ j => rw [tail,tail]; exact ih _ (by simpa using e)

end FormLang.Machine.ObjectLayout
