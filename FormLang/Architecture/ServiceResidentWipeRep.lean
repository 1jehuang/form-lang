import FormLang.Architecture.ServiceResidentWipeCode
import FormLang.Architecture.BootByteWalk

/-! Forward qword operations after CLI, CLD and XOR EAX,EAX, with explicit
byte RAM. The visit sequence is in execution order. Each completed MOV or
STOSQ writes eight consecutive bytes, even at the unaligned TSS.RSP0 site.
REPE SCASQ stops at the first nonzero word. A missing observation models an
incomplete path with no output, not an x86 exception handler. Costs count
word operations, not instruction retirement, cache transactions or cycles. -/
namespace FormLang.Architecture.ServiceResidentWipe
open BootByteWalk (Bytes readLE word)

def Span.visits (s : Span) : List Nat :=
  (List.range s.count).map fun i => s.base + 8*i

def targets (runs : List Span) := runs.flatMap Span.visits

theorem visit (s : Span) (i : Nat) (hi : i < s.count) :
    s.visits[i]? = some (s.base + 8*i) := by
  simp [Span.visits, hi]

theorem target_count (runs : List Span) :
    (targets runs).length = (runs.map Span.count).sum := by
  induction runs with
  | nil => rfl
  | cons s rest ih =>
    simp only [targets, List.flatMap_cons, List.length_append, Span.visits,
      List.length_map, List.length_range, List.map_cons, List.sum_cons]
    exact congrArg (s.count + ·) ih

def Covers (xs : List Nat) (a : Nat) : Prop := ∃ p ∈ xs, p ≤ a ∧ a < p+8

instance (xs : List Nat) (a : Nat) : Decidable (Covers xs a) := by
  unfold Covers
  infer_instance

theorem covers_cons (s : Span) (rest : List Span) (a : Nat) :
    Covers (targets (s :: rest)) a ↔
      (s.base ≤ a ∧ a < s.base + 8*s.count) ∨ Covers (targets rest) a := by
  simp only [Covers, targets, List.flatMap_cons, List.mem_append, Span.visits,
    List.mem_map, List.mem_range]
  constructor
  · rintro ⟨p,h,lo,hi⟩
    rcases h with ⟨i,hi',rfl⟩ | mem
    · left; omega
    · exact .inr ⟨p,mem,lo,hi⟩
  · rintro (⟨lo,hi⟩ | ⟨p,mem,lo,hi⟩)
    · exact ⟨_,.inl ⟨(a-s.base)/8,by omega,rfl⟩,by omega,by omega⟩
    · exact ⟨p,.inr mem,lo,hi⟩

theorem covers_nil (a : Nat) : ¬ Covers (targets []) a := by simp [Covers,targets]

private def store (m : Bytes) (p : Nat) : Bytes :=
  fun a => if p ≤ a ∧ a < p+8 then 0 else m a

def erase (xs : List Nat) (m : Bytes) : Bytes := xs.foldl store m

/-- Applies also to any prefix of the sequence, not just completed runs. -/
theorem erase_exact (xs : List Nat) (m : Bytes) (a : Nat) :
    erase xs m a = if Covers xs a then 0 else m a := by
  induction xs generalizing m with
  | nil => simp [erase,Covers]
  | cons p ps ih =>
    change erase ps (store m p) a = _
    rw [ih]
    have h : Covers (p :: ps) a ↔ (p ≤ a ∧ a < p+8) ∨ Covers ps a := by simp [Covers]
    by_cases ha : Covers ps a
    · simp [h,ha]
    · simp [h,ha,store]

theorem prefix_frame (xs : List Nat) (m : Bytes) (n a : Nat) (off : ¬ Covers xs a) :
    erase (xs.take n) m a = m a := by
  rw [erase_exact]
  apply ite_eq_right
  rintro ⟨p,h,lo,hi⟩
  exact off ⟨p,List.mem_of_mem_take h,lo,hi⟩

abbrev Read := Nat → Option Nat

def memory (m : Bytes) : Read := fun p => some (word m p)

structure Scan where
  equal : Option Bool
  probes : Nat

/-- Concatenating the three schedules models the JNE after each REPE:
there is no observation from the next range after a mismatch. -/
def scan (rd : Read) : List Nat → Scan
  | [] => ⟨some true,0⟩
  | p :: ps =>
    if rd p = some 0 then
      let r := scan rd ps
      ⟨r.equal,r.probes+1⟩
    else ⟨(rd p).map (fun _ => false),1⟩

theorem scan_iff (rd : Read) (xs : List Nat) :
    (scan rd xs).equal = some true ↔ ∀ p ∈ xs, rd p = some 0 := by
  induction xs with
  | nil => simp [scan]
  | cons p ps ih =>
    by_cases hit : rd p = some 0
    · simp [scan,hit,ih]
    · rw [scan,ite_eq_right hit]
      simp only [List.forall_mem_cons, hit, false_and, iff_false]
      cases rd p <;> simp

theorem scan_bound (rd : Read) (xs : List Nat) : (scan rd xs).probes ≤ xs.length := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons p ps ih =>
    rw [scan,List.length_cons]
    split <;> simp only <;> omega

/-- A matched prefix costs precisely one probe per address. -/
theorem scan_prefix (rd : Read) (pre rest : List Nat) (ok : ∀ p ∈ pre, rd p = some 0) :
    scan rd (pre ++ rest) = ⟨(scan rd rest).equal,pre.length + (scan rd rest).probes⟩ := by
  induction pre with
  | nil => simp
  | cons p ps ih =>
    rw [List.cons_append,scan,ite_eq_left (ok p (by simp)),ih (fun q h => ok q (by simp [h]))]
    simp only [List.length_cons, Nat.succ_add]

theorem scan_complete (rd : Read) (xs : List Nat) (ok : (scan rd xs).equal = some true) :
    scan rd xs = ⟨some true,xs.length⟩ := by
  simpa [scan] using scan_prefix rd xs [] ((scan_iff rd xs).mp ok)

/-- The first failed probe is counted, its suffix is not. A missing word
prevents any status. A returned nonzero word clears ZF. -/
theorem scan_first_bad (rd : Read) (pre rest : List Nat) (p : Nat)
    (ok : ∀ a ∈ pre, rd a = some 0) (bad : rd p ≠ some 0) :
    scan rd (pre ++ p :: rest) = ⟨(rd p).map (fun _ => false),pre.length + 1⟩ := by
  rw [scan_prefix rd pre _ ok,scan,ite_eq_right bad]

theorem zero_iff (m : Bytes) (p n : Nat) :
    readLE m p n = 0 ↔ ∀ a, p ≤ a → a < p+n → m a = 0 := by
  induction n generalizing p with
  | zero => simp [readLE]; intros; omega
  | succ n ih =>
    rw [readLE]
    constructor
    · intro eq a lo hi
      by_cases h : p = a
      · subst a; apply UInt8.toNat_inj.mp; simp only [UInt8.toNat_zero]; omega
      · exact (ih (p+1)).mp (by omega) a (by omega) (by omega)
    · intro ok
      rw [ok p (by omega) (by omega), (ih (p+1)).mpr (fun a lo hi => ok a (by omega) (by omega))]
      rfl

theorem scan_bytes (m : Bytes) (xs : List Nat) :
    (scan (memory m) xs).equal = some true ↔ ∀ a, Covers xs a → m a = 0 := by
  simp only [scan_iff, memory, Option.some.injEq, word, zero_iff]
  constructor
  · rintro h a ⟨p,mem,lo,hi⟩; exact h p mem a lo hi
  · intro h p mem a lo hi; exact h a ⟨p,mem,lo,hi⟩

theorem scan_dirty (m : Bytes) (xs : List Nat) {a : Nat} (inside : Covers xs a)
    (dirty : m a ≠ 0) : (scan (memory m) xs).equal = some false := by
  have total : (scan (memory m) xs).equal ≠ none := by
    clear inside
    induction xs with
    | nil => simp [scan]
    | cons p ps ih =>
      rw [scan]
      split
      · exact ih
      · simp [memory]
  have no : (scan (memory m) xs).equal ≠ some true :=
    fun h => dirty ((scan_bytes m xs).mp h a inside)
  cases h : (scan (memory m) xs).equal with
  | none => contradiction
  | some v => cases v <;> first | rfl | contradiction

end FormLang.Architecture.ServiceResidentWipe
