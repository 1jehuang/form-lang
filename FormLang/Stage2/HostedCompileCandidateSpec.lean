import FormLang.Stage2.HostedCompileRun
import FormLang.Stage2.ProofDriverMemory

/-!
# Slot 23: the one proof-enabled ELF candidate

Everything below is projected from the state at `final_image`, after any
SIMD payload installation. In particular neither a list of ISA words nor
an ELF supplied by a caller is an input. `Valid` is precisely the pair of
end-pointer checks and the per-word check at `copy_elf`, not a claim about
the compiler, the ELF format, or the proof service.
-/
namespace FormLang.Stage2.HostedCompile.Candidate
open ProofDriver SelfHost SelfHost.Stage1

structure Input (s : St) : Prop where
  kind : s.regs R.kind = 1
  ext : s.regs R.ext ≠ 0
  image : s.regs R.image = 18874368 ∨ s.regs R.image = 9000000
  bound : s.regs R.w ≤ 524288
  aligned : 4 ∣ s.regs R.w

def elfLen (s : St) := s.mem 22020095 - 5242880

def image (s : St) := read s.mem (s.regs R.image) (s.regs R.w)

def elf (s : St) := read s.mem 22020096 (elfLen s)

def payload (s : St) := read s.mem 22025216 (elfLen s - 5120)

def Valid (s : St) : Prop :=
  5248000 < s.mem 22020095 ∧ s.mem 22020095 ≤ 5489664 ∧
  ∀ i < elfLen s, s.mem (22020096 + i) ≤ 4294967295

variable {s : St}

@[simp] theorem image_length : (image s).length = s.regs R.w := read_length
@[simp] theorem elf_length : (elf s).length = elfLen s := read_length
@[simp] theorem payload_length : (payload s).length = elfLen s - 5120 := read_length

theorem Valid.size (ok : Valid s) : 5120 < elfLen s ∧ elfLen s ≤ 246784 := by
  obtain ⟨lo,hi,_⟩ := ok
  unfold elfLen
  omega

theorem Valid.payloadSize (ok : Valid s) :
    0 < (payload s).length ∧ (payload s).length ≤ 241664 := by
  have := ok.size
  rw [payload_length]
  omega

theorem Valid.words (ok : Valid s) : ∀ x ∈ elf s, x ≤ 4294967295 := by
  intro x hx
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hx
  have src : At s.mem 22020096 (elf s) := read_at
  rw [← src i hi]
  exact ok.2.2 i (elf_length ▸ hi)

theorem read_join (m : RAM) (a n k : Nat) :
    read m a (n + k) = read m a n ++ read m (a+n) k := by
  have here : At m a (read m a n ++ read m (a+n) k) := by
    rw [At_append,read_length]
    exact ⟨read_at,read_at⟩
  simpa only [List.length_append,read_length] using read_eq here

/-- The payload quoted by the proof driver is the suffix of that very
candidate, not a second image sampled after the call. -/
theorem Valid.split (ok : Valid s) : elf s = read s.mem 22020096 5120 ++ payload s := by
  have n := ok.size.1
  have eq := read_join s.mem 22020096 5120 (elfLen s - 5120)
  rw [Nat.add_sub_of_le (Nat.le_of_lt n)] at eq
  exact eq

theorem Valid.suffix (ok : Valid s) : (elf s).drop 5120 = payload s := by
  rw [ok.split,List.drop_append,read_length,Nat.sub_self,List.drop_zero]
  rw [List.drop_eq_nil_of_le (by rw [read_length]; exact Nat.le_refl _),List.nil_append]

/-- Fields common to the state just before line 487 and the event's
actual request memory (which additionally contains command 21 at 9999). -/
structure Layout (s : St) (h : RAM) : Prop where
  isa : At h 2100000 (image s)
  candidate : At h 3700000 (elf s)
  base : h 72 = 3700000
  bytes : h 73 = 4 * (elf s).length
  width : h 74 = 4
  status : h 75 = 37
  saved : h 76 = (image s).length
  pointer : h 12002 = 2100000
  words : h 12003 = (image s).length
  quoted : h 12014 = (payload s).length
  frame : ∀ a, a ≠ 9999 → (a < 72 ∨ 76 < a) → a ≠ 12002 → a ≠ 12003 → a ≠ 12014 →
    (a < 2100000 ∨ 2100000 + s.regs R.w ≤ a) → (a < 3700000 ∨ 3700000 + elfLen s ≤ a) →
    h a = s.mem a

structure Copied (s t : St) : Prop extends Layout s t.mem where
  valid : Valid s
  port : t.mem 9999 = s.mem 9999
  start : t.regs R.start = 22020096
  w : t.regs R.w = elfLen s
  p : t.regs R.p = elfLen s
  n : t.regs R.n = 4 * (elf s).length
  regs : ∀ r, r ≠ R.p → r ≠ R.start → r ≠ R.w → r ≠ R.n → t.regs r = s.regs r

/-- Rejection on the end-pointer guards performs no ELF writes. Rejection
inside the loop copies exactly the strict prefix before the first bad word.
In neither case is the payload length, output descriptor or port updated. -/
structure Rejected (s t : St) : Prop where
  status : t.mem 75 = 37
  saved : t.mem 76 = (image s).length
  isa : At t.mem 2100000 (image s)
  start : t.regs R.start = 22020096
  regs : ∀ r, r ≠ R.p → r ≠ R.start → r ≠ R.w → t.regs r = s.regs r
  stopped : ∃ k,
    (((s.mem 22020095 ≤ 5248000 ∨ 5489664 < s.mem 22020095) ∧ k = 0 ∧
       t.regs R.p = s.regs R.w ∧ t.regs R.w = s.mem 22020095) ∨
     (5248000 < s.mem 22020095 ∧ s.mem 22020095 ≤ 5489664 ∧ k < elfLen s ∧
       (∀ i < k, s.mem (22020096 + i) ≤ 4294967295) ∧ 4294967295 < s.mem (22020096 + k) ∧
       t.regs R.p = k ∧ t.regs R.w = elfLen s)) ∧
    At t.mem 3700000 (read s.mem 22020096 k) ∧
    ∀ a, a ≠ 75 → a ≠ 76 → (a < 2100000 ∨ 2100000 + s.regs R.w ≤ a) →
      (a < 3700000 ∨ 3700000 + k ≤ a) → t.mem a = s.mem a

end FormLang.Stage2.HostedCompile.Candidate
