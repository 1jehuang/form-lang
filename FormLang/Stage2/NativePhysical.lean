import FormLang.Stage2.NativeMapping
import FormLang.Stage2.NativeEntry

/-! Sequential, non-interfering little-endian RAM. The translation used for
all eight bytes is the static production walk, not a claim about a live TLB.
The host's injection, access permissions and absence of hardware faults are
preconditions. UART, instruction fetch and execution of the loader are excluded. -/
namespace FormLang.Stage2.NativePhysical
open Isa Backend.Rv64 NativeMapping NativeBootstrap Front

abbrev Bytes := Nat → UInt8

def readLE (m : Bytes) (p : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => (m p).toNat + 256 * readLE m (p+1) n

def digit (v d : Nat) := UInt8.ofNat (v / 256^d)

def store (m : Bytes) (p v : Nat) : Bytes := fun q =>
  if p ≤ q ∧ q < p+8 then digit v (q-p) else m q

private theorem decode {m : Bytes} {p v n : Nat} (small : v < 256^n)
    (bytes : ∀ d < n, m (p+d) = digit v d) : readLE m p n = v := by
  induction n generalizing p v with
  | zero => simp only [Nat.pow_zero] at small; rw [readLE]; omega
  | succ n ih =>
    rw [Nat.pow_succ] at small
    have tail : readLE m (p+1) n = v / 256 := by
      apply ih (by omega)
      intro d hd
      rw [Nat.add_assoc, Nat.add_comm 1 d, bytes _ (by omega)]
      simp only [digit,Nat.div_div_eq_div_mul,Nat.pow_succ',Nat.mul_comm 256]
    rw [readLE, tail, ← Nat.add_zero p, bytes 0 (by omega)]
    simp only [digit,Nat.pow_zero,Nat.div_one,UInt8.toNat_ofNat']
    omega

/-- The host places zero-extended text cells in otherwise cleared data RAM.
No condition is imposed on the bytes outside mapped cells. -/
def Injected (m : Bytes) (text : List Nat) : Prop :=
  ∀ a, Mapped a → ∀ d < 8, m (wordPA a + d) =
    digit (if TXT ≤ a ∧ a < TXT + text.length then text[a-TXT]! else 0) d

def Corresponds (m : Bytes) (t : RSt) : Prop :=
  ∀ a, Mapped a → readLE m (wordPA a) 8 = targetMemory GP_VA t a

theorem injected_entry {m text} (h : Injected m text) (small : ∀ v ∈ text, v < 2^64) :
    Corresponds m (initialTarget text) := by
  intro a ha
  have fit : (if TXT ≤ a ∧ a < TXT + text.length then text[a-TXT]! else 0) < 256^8 := by
    split
    · rw [getElem!_pos _ _ (by omega)]
      exact small _ (List.getElem_mem _)
    · decide
  rw [decode fit (h a ha)]
  simp only [targetMemory,initialTarget]
  split <;> split
  · rw [show (GP_VA+8*a-(GP_VA+8*TXT))/8 = a-TXT by omega]
  · omega
  · omega
  · rfl

/-- Address contract for one aligned doubleword operation. -/
def Access (va p : Nat) : Prop :=
  va % 8 = 0 ∧ p % 8 = 0 ∧ DATA_PA ≤ p ∧ p+8 ≤ RAM + 0x10000000 ∧
    ∀ d < 8, translate (va+d) = some (p+d)

theorem mapped_access {a} (h : Mapped a) : Access (GP_VA + 8*a) (wordPA a) := by
  refine ⟨by unfold GP_VA; omega,wordPA_aligned _,(wordPA_bounds h).1,(wordPA_bounds h).2,?_⟩
  intro d hd
  rw [Nat.add_assoc, Nat.mul_comm 8 a]
  exact translate_byte h hd

theorem store_frame {m p q v} (outside : q < p ∨ p+8 ≤ q) : store m p v q = m q := by
  rw [store,ite_eq_right (by omega)]

private theorem read_congr {m m' : Bytes} {p n : Nat}
    (same : ∀ d < n, m (p+d) = m' (p+d)) : readLE m p n = readLE m' p n := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    have head : m p = m' p := same 0 (by omega)
    rw [readLE,readLE,head,ih]
    intro d hd
    rw [Nat.add_assoc]
    exact same _ (by omega)

theorem store_preserves {m t a v} (rel : Corresponds m t) (small : v < 2^64) :
    Corresponds (store m (wordPA a) v) { t with mem := upd t.mem (GP_VA + 8*a) v } := by
  intro b hb
  simp only [targetMemory,upd]
  by_cases eq : b = a
  · subst b
    rw [ite_eq_left rfl]
    apply decode small
    intro d hd
    rw [store,ite_eq_left (by omega),Nat.add_sub_cancel_left]
  · rw [ite_eq_right (by omega), ← show readLE m (wordPA b) 8 = t.mem (GP_VA + 8*b) from rel b hb]
    have frame : ∀ d < 8, store m (wordPA a) v (wordPA b+d) = m (wordPA b+d) := by
      intro d hd
      apply store_frame
      by_cases lo : wordPA b+d < wordPA a
      · exact .inl lo
      by_cases hi : wordPA a+8 ≤ wordPA b+d
      · exact .inr hi
      exact False.elim (eq (wordPA_byte_injective hd
        (show wordPA b+d-wordPA a < 8 by omega) (by omega)).1)
    exact read_congr frame

theorem load_exec {m t a rs rd} (rel : Corresponds m t) (ha : Mapped a)
    (addr : t.rd rs = GP_VA + 8*a) :
    Access (t.rd rs) (wordPA a) ∧
    t.set rd (readLE m (wordPA a) 8) = exec1 (.ld rd rs) t ∧
    Corresponds m (exec1 (.ld rd rs) t) := by
  rw [exec1,addr,rel a ha]
  refine ⟨mapped_access ha,rfl,?_⟩
  unfold RSt.set
  split <;> exact rel

theorem store_exec {m t a rs src} (rel : Corresponds m t) (ha : Mapped a)
    (addr : t.rd rs = GP_VA + 8*a) (small : t.rd src < 2^64) :
    Access (t.rd rs) (wordPA a) ∧
    Corresponds (store m (wordPA a) (t.rd src)) (exec1 (.sd src rs) t) := by
  rw [exec1,addr]
  exact ⟨mapped_access ha,store_preserves rel small⟩

/-- The host can extract the same publication from physical cells when the
end cursor stays within the window. No assumption on unrelated RAM is needed. -/
theorem physical_output {m t} (rel : Corresponds m t)
    (room : targetMemory GP_VA t (NativeElf.base-1) ≤ 0x1000000) :
    output (fun a => readLE m (wordPA a) 8) = output (targetMemory GP_VA t) := by
  simp only [output]
  rw [rel _ (show Mapped (NativeElf.base-1) from by unfold Mapped; decide)]
  apply congrArg words32
  apply List.map_congr_left
  intro i hi
  rw [List.mem_range] at hi
  apply rel
  unfold NativeElf.base at *
  exact ⟨by omega,.inr (by omega)⟩

end FormLang.Stage2.NativePhysical
