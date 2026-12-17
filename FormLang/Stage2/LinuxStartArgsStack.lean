import FormLang.Stage2.LinuxStartArgsMachine
import FormLang.Stage2.HostPortWindow
import FormLang.Stage2.HostPathScan

/-!
# Initial process bytes and translated argv stores

Use the outer window with `sp` equal to the process RSP throughout `_start`.
Its mapped word at SP contains argc. The next three qwords, at the very same
addresses as `LinuxExec.bank sp 0..2`, contain argv pointers, not abstract
registers. Nothing assumes the contents of a second logical word memory.
The ELF loader, the initial Linux stack, clear DF and the ordinary stable
translations remain environment obligations. No contiguity or ASCII is
required of the physical string bytes.
-/
namespace FormLang.Stage2.LinuxStart.Args
open Artifact (Bytes)
open Hardware MemoryAccess HostPort
open LinuxExec (State bank)
open LinuxSeed (hostBase hostWords)
open SimdGuest.Host (lower)

/-- A readable user byte outside the translated host arena. -/
structure ByteAt (w : Window) (x : State) (a : Nat) (b : UInt8) : Prop where
  canonical : a < 2^47
  mapped : ∃ p, check w.env .read a = .ok p ∧ OffRAM w p ∧ x.mem p = b

/-- Bytes exclude the first NUL, whose mapping is checked too. -/
inductive CString (w : Window) (x : State) : Nat → Bytes → Prop where
  | nil {a} : ByteAt w x a 0 → CString w x a []
  | cons {a b t} : ByteAt w x a b → b ≠ 0 → CString w x (a+1) t → CString w x a (b :: t)

def argv (w : Window) (x : State) (i : Nat) := w.word x.mem (bank w.sp i)

/-- The word after all three converted strings, counting their terminators. -/
def next (c : Nat) (s : Bytes) := c + s.length + 1

def endPos (prog src out : Bytes) := next (next (next 100000 prog) src) out

/-- Initial bytes only. Neither the null pointer following argv nor envp is
read on this segment. The bound includes all three stored zero words. -/
structure Initial (w : Window) (x : State) (prog src out : Bytes) : Prop where
  sp : (x.reg .rsp).toNat = w.sp
  df : x.df = false
  argc : w.word x.mem w.sp = 3
  program : CString w x (argv w x 0) prog
  source : CString w x (argv w x 1) src
  target : CString w x (argv w x 2) out
  fits : endPos prog src out ≤ 200000
  bss : ∀ i, i < hostWords → (view w x).mem i = 0

structure Regs (w : Window) (x : State) : Prop where
  sp : (x.reg .rsp).toNat = w.sp
  base : (x.reg .r15).toNat = hostBase
  limit : (x.reg .r14).toNat = hostWords
  r8 : (x.reg .r8).toNat = 3
  df : x.df = false

/-- d counts the claimed argv entries, c is the next free destination. -/
structure Pos (w : Window) (x : State) (d c : Nat) : Prop extends Regs w x where
  index : (x.reg .rdx).toNat = d
  cursor : (x.reg .rcx).toNat = c

def Frame (w : Window) (x y : State) := ∀ p, OffRAM w p → y.mem p = x.mem p

/-- One actual translated qword write with its physical and word frames. -/
structure Wrote (w : Window) (x y : State) (i v : Nat) : Prop where
  frame : Frame w x y
  hit : (view w y).mem i = v
  away : ∀ j, j < hostWords → j ≠ i → (view w y).mem j = (view w x).mem j

variable {w : Window} {x y z : State} {a d c i v : Nat} {b : UInt8}

theorem Frame.refl (w : Window) (x : State) : Frame w x x := fun _ _ => rfl

theorem Frame.trans (h : Frame w x y) (g : Frame w y z) : Frame w x z :=
  fun p hp => (g p hp).trans (h p hp)

theorem Frame.pointer (h : Frame w x y) (hd : d < 3) : argv w y d = argv w x d :=
  word_eq (w := w) fun p hp => h p fun _ ha => fullBank w ha (by omega : d ≤ 26) p hp

/-- MOVZX's 1-byte load really resolves, reads and decodes the byte in the
original stack image, even after stores through the same memory environment. -/
theorem ByteAt.load (h : ByteAt w x a b) (same : Frame w x y) :
    MemoryAccess.load w.env y.mem a 1 = .ok b.toNat := by
  obtain ⟨p,mapped,away,value⟩ := h.mapped
  have rd : resolve w.env .read a 1 = .ok [p] := by rw [resolve,mapped]; rfl
  rw [MemoryAccess.load,rd]
  change (Except.ok (y.mem p).toNat : Except Error Nat) = _
  rw [same p away,value]

theorem wrote (mem : y.mem = w.put x.mem (lower i) v) (hi : i < hostWords) (hv : v < 2^64) :
    Wrote w x y i v := by
  refine ⟨fun p hp => ?_,?_,fun j hj ne => ?_⟩
  · rw [mem]; exact encode_frame _ _ _ _ (hp i hi)
  · change w.word y.mem (lower i) = v
    rw [mem,fullPut w hi _ _ hv]
  · change w.word y.mem (lower j) = _
    rw [mem,w.disjoint (fullApart w hi hj ne)]
    rfl

theorem write_word (w : Window) (x : State) (fall v : Nat) (hi : i < hostWords) :
    write w.env fall x (lower i) v = some (fall,{x with mem := w.put x.mem (lower i) v}) := by
  rw [write,MemoryAccess.store,fullWrite w hi]; rfl

theorem indexed_eq {r} (base : (x.reg .r15).toNat = hostBase) (idx : (x.reg r).toNat = i)
    (hi : i < hostWords) : indexed x r = lower i := by
  rw [indexed,base,idx,lower,Nat.mod_eq_of_lt]
  unfold hostWords at hi
  unfold hostBase; omega

/-- The actual indexed qword MOV in either loop. -/
theorem storeAt {r s pc len} (base : (x.reg .r15).toNat = hostBase)
    (idx : (x.reg r).toNat = i) (val : (x.reg s).toNat = v) (hi : i < hostWords) :
    tick w.env pc len x (.storeAt r s) =
      some (pc+len,{x with mem := w.put x.mem (lower i) v}) := by
  rw [tick,indexed_eq base idx hi,val]
  exact write_word w x _ v hi

/-- INC on a dword, including the high-half clearing on the 64-bit register. -/
theorem inc32_eq {r} (eq : (x.reg r).toNat = i) (hi : i+1 < 2^32) :
    ((inc32 x r).reg r).toNat = i+1 := by
  simp only [inc32,State.setFlags,State.set,ite_true]
  rw [eq,Nat.mod_eq_of_lt hi]
  exact Nat.mod_eq_of_lt (show i+1 < 2^64 by omega)

end FormLang.Stage2.LinuxStart.Args
