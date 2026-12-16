import FormLang.Stage2.LinuxExecMachine
import FormLang.Stage2.LinuxExecSlots
import FormLang.Hardware.YmmMemory

/-! Physical RAM and the `invoke` call frame. Translation is stable over a
module call. Only ordinary RAM is admitted. Virtual addresses of different
words in the sandbox must not alias physically, but pages need not be
contiguous, nor even the bytes within a word. RX integrity is independent. -/
namespace FormLang.Stage2.LinuxExec
open LinuxSeed Hardware MemoryAccess
open SysVLeaf (Gpr)

/-- On entry, CALL has pushed a return word immediately below the 216-byte
register bank allocated by `sub rsp,0xd8`. RBP points to register 12. -/
def bank (sp r : Nat) := sp + 8 + 8*r

def arena (a : Nat) := guestBase + 8*a

def returnIP : Nat := 0x33c

inductive Owned (sp : Nat) : Nat → Prop where
  | reg {r} : r ≤ 26 → Owned sp (bank sp r)
  | ram {a} : a < guestWords → Owned sp (arena a)

/-- Admissible address translations of the stack and guest RAM, in byte
order. Read and write permissions are checked separately by the machine.
The return address only needs read permission. -/
structure Window where
  env : Env
  sp : Nat
  above : guestBase + 8*guestWords ≤ sp
  canonical : sp + 224 ≤ 2^47
  ps : Nat → List Nat
  read : ∀ a, Owned sp a ∨ a = sp → resolve env .read a 8 = .ok (ps a)
  write : ∀ a, Owned sp a → resolve env .write a 8 = .ok (ps a)
  distinct : ∀ a, Owned sp a → (ps a).Nodup
  apart : ∀ a b, Owned sp a → Owned sp b ∨ b = sp → b ≠ a → ∀ p ∈ ps b, p ∉ ps a

namespace Window
variable (w : Window)

def word (m : Ram) (a : Nat) := MemoryAccess.decode m (w.ps a)

def put (m : Ram) (a v : Nat) := MemoryAccess.encode m v (w.ps a)

/-- Exact byte frame, including bytes outside both the stack bank and the
entire guest arena. It does not grant a write to the CALL return slot. -/
def Outside (p : Nat) := ∀ a, Owned w.sp a → p ∉ w.ps a

theorem bank_ne_arena {r a} (ha : a < guestWords) : bank w.sp r ≠ arena a := by
  have := w.above
  unfold bank arena; omega

theorem below {a} (h : Owned w.sp a) : w.sp ≠ a := by
  have := w.above
  cases h <;> simp only [bank, arena] <;> omega

theorem length {a} (h : Owned w.sp a) : (w.ps a).length = 8 :=
  ((resolve_ok_iff ..).mp (w.write a h)).1

private theorem decode_lt (m : Ram) (ps : List Nat) : MemoryAccess.decode m ps < 256^ps.length := by
  induction ps with
  | nil => exact Nat.zero_lt_succ 0
  | cons p ps ih =>
    rw [MemoryAccess.decode, List.length_cons, Nat.pow_succ']
    have := (m p).toNat_lt
    omega

theorem word_lt {a} (h : Owned w.sp a) (m : Ram) : w.word m a < 2^64 := by
  have lt := decode_lt m (w.ps a)
  rw [w.length h] at lt
  exact lt

theorem loaded {a} (h : Owned w.sp a ∨ a = w.sp) (m : Ram) :
    load w.env m a 8 = .ok (w.word m a) := by rw [load, w.read a h]; rfl

theorem stored {a} (h : Owned w.sp a) (m : Ram) (v : Nat) :
    store w.env m a 8 v = .ok (w.put m a v) := by rw [store, w.write a h]; rfl

theorem word_put {a} (h : Owned w.sp a) (m : Ram) (v : UInt64) :
    w.word (w.put m a v.toNat) a = v.toNat := by
  rw [word, put, YmmMemory.decode_encode _ _ _ (w.distinct a h), w.length h,
    Nat.mod_eq_of_lt v.toNat_lt]

theorem other {a b} (h : Owned w.sp a) (hb : Owned w.sp b ∨ b = w.sp) (diff : b ≠ a)
    (m : Ram) (v : Nat) : w.word (w.put m a v) b = w.word m b := by
  have sep := w.apart a b h hb diff
  unfold word
  generalize w.ps b = ps at sep ⊢
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [List.forall_mem_cons] at sep
    rw [MemoryAccess.decode, MemoryAccess.decode, ih sep.2, put, encode_frame _ _ _ _ sep.1]

end Window

/-- Calling convention established by `invoke` is the environment boundary.
The model does not require SysV stack alignment for this private call. -/
structure Entry (w : Window) (x : State) : Prop where
  sp : (x.reg .rsp).toNat = w.sp
  bp : (x.reg .rbp).toNat = w.sp + 8 + 96
  base : (x.reg .r15).toNat = guestBase
  limit : (x.reg .r14).toNat = guestWords
  df : x.df = false
  ret : w.word x.mem w.sp = imageBase + returnIP

/-- No unwritten register or physical byte can be silently changed between
slots. RAX, RDX and CF/ZF are scratch. All 27 Form registers have storage,
including register zero. Guest word 9999 has no special status. -/
structure Rel (w : Window) (initial : State) (s : Isa.MSt) (x : State) : Prop extends Entry w x where
  regs : ∀ r, r ≤ 26 → w.word x.mem (bank w.sp r) = s.regs r
  ram : ∀ a, a < guestWords → w.word x.mem (arena a) = s.mem a
  keep : ∀ q, q ≠ .rax → q ≠ .rdx → x.reg q = initial.reg q
  frame : ∀ p, w.Outside p → x.mem p = initial.mem p

variable {w : Window} {initial x y : State} {s : Isa.MSt}

def view (w : Window) (x : State) : Isa.MSt :=
  ⟨fun r => w.word x.mem (bank w.sp r), fun a => w.word x.mem (arena a)⟩

theorem Entry.rel (h : Entry w x) : Rel w x (view w x) x :=
  ⟨h, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩

theorem Entry.address (h : Entry w x) {r : Nat} (hr : r ≤ 26) :
    x.bp (bankDisp r) = bank w.sp r := by
  have bound := w.canonical
  have effect := (disp_bank hr).1
  rw [State.bp, h.bp, signed8, bankDisp_nat, bank]
  omega

theorem Entry.index (h : Entry w x) {a : Nat} (eq : (x.reg .rax).toNat = a)
    (ha : a < guestWords) : x.sib = arena a := by
  rw [State.sib, h.base, eq, arena, Nat.mod_eq_of_lt]
  unfold guestWords at ha
  unfold guestBase; omega

namespace Rel

theorem word {r} (h : Rel w initial s x) (hr : r ≤ 26) : s.regs r < 2^64 := by
  rw [← h.regs r hr]; exact w.word_lt (.reg hr) _

theorem mword {a} (h : Rel w initial s x) (ha : a < guestWords) : s.mem a < 2^64 := by
  rw [← h.ram a ha]; exact w.word_lt (.ram ha) _

theorem read {r} (h : Rel w initial s x) (hr : r ≤ 26) :
    load w.env x.mem (x.bp (bankDisp r)) 8 = .ok (s.regs r) := by
  rw [h.address hr, w.loaded (.inl (.reg hr)), h.regs r hr]

theorem scratch (h : Rel w initial s x) (mem : y.mem = x.mem) (df : y.df = x.df)
    (keep : ∀ q, q ≠ .rax → q ≠ .rdx → y.reg q = x.reg q) : Rel w initial s y := by
  refine ⟨⟨?_,?_,?_,?_,df.trans h.df,by rw [mem,h.ret]⟩, ?_, ?_, ?_, ?_⟩
  · rw [keep .rsp (by decide) (by decide), h.sp]
  · rw [keep .rbp (by decide) (by decide), h.bp]
  · rw [keep .r15 (by decide) (by decide), h.base]
  · rw [keep .r14 (by decide) (by decide), h.limit]
  · rw [mem]; exact h.regs
  · rw [mem]; exact h.ram
  · exact fun q a d => (keep q a d).trans (h.keep q a d)
  · rw [mem]; exact h.frame

theorem setA (h : Rel w initial s x) (v : UInt64) : Rel w initial s (x.set .rax v) :=
  h.scratch rfl rfl fun _ a _ => ite_eq_right a

theorem setD (h : Rel w initial s x) (v : UInt64) : Rel w initial s (x.set .rdx v) :=
  h.scratch rfl rfl fun _ _ d => ite_eq_right d

private theorem put {a} (h : Rel w initial s x) (own : Owned w.sp a) (v : UInt64)
    {t : Isa.MSt}
    (reg : ∀ r, r ≤ 26 → w.word (w.put x.mem a v.toNat) (bank w.sp r) = t.regs r)
    (ram : ∀ b, b < guestWords → w.word (w.put x.mem a v.toNat) (arena b) = t.mem b) :
    Rel w initial t {x with mem := w.put x.mem a v.toNat} := by
  refine ⟨⟨h.sp,h.bp,h.base,h.limit,h.df,?_⟩, reg, ram, h.keep, ?_⟩
  · exact (w.other own (.inr rfl) (w.below own) x.mem v.toNat).trans h.ret
  · intro p hp
    exact (encode_frame _ x.mem v.toNat p (hp a own)).trans (h.frame p hp)

theorem save {r} (h : Rel w initial s x) (hr : r ≤ 26) (v : UInt64) :
    Rel w initial {s with regs := Isa.upd s.regs r v.toNat}
      {x with mem := w.put x.mem (bank w.sp r) v.toNat} := by
  apply h.put (.reg hr) v
  · intro q hq
    by_cases same : q = r
    · subst q; exact (w.word_put (.reg hr) _ v).trans (ite_eq_left rfl).symm
    · refine (w.other (.reg hr) (.inl (.reg hq)) ?_ _ _).trans ((h.regs q hq).trans (ite_eq_right same).symm)
      unfold bank; omega
  · intro a ha
    exact (w.other (.reg hr) (.inl (.ram ha)) (w.bank_ne_arena ha).symm _ _).trans (h.ram a ha)

theorem store {a} (h : Rel w initial s x) (ha : a < guestWords) (v : UInt64) :
    Rel w initial {s with mem := Isa.upd s.mem a v.toNat}
      {x with mem := w.put x.mem (arena a) v.toNat} := by
  apply h.put (.ram ha) v
  · intro r hr
    exact (w.other (.ram ha) (.inl (.reg hr)) (w.bank_ne_arena ha) _ _).trans (h.regs r hr)
  · intro b hb
    by_cases same : b = a
    · subst b; exact (w.word_put (.ram ha) _ v).trans (ite_eq_left rfl).symm
    · refine (w.other (.ram ha) (.inl (.ram hb)) ?_ _ _).trans ((h.ram b hb).trans (ite_eq_right same).symm)
      unfold arena; omega

end Rel
end FormLang.Stage2.LinuxExec
