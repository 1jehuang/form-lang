import FormLang.Stage2.LinuxPackHost

/-!
# A word model for simulating verified transfers

These are **proof-only** addresses, not the physical layout of the caller.
Name each arena cell by its virtual address in the cached model. Populate
the rest of this model's TLB with supervisor-only entries, including the
dirty bit so even a store cannot fall through to a page walk. Thus every
successful cached access is to an arena word, where we can replay it on
the caller's independently translated bytes.
-/
namespace FormLang.Stage2.HostPort.Pack
open LinuxSeed (hostBase hostWords)
open Backend.X64 (cell XSt)
open LinuxPort (addr)

def Inside (a : Nat) := hostBase ≤ a ∧ a < hostBase + 8*hostWords

def table (_ page : Nat) : Option Nat :=
  some (if 65536 ≤ page ∧ page < 131072 then page * 4096 + 70 else 64)

structure Isolated (s : X86.MSt) : Prop where
  user : s.cpl = 3
  keys : s.pkru = 0
  pages : s.tlb = table

variable {s : X86.MSt} {a : Nat} {wr : Bool}

theorem Inside.cellIndex (h : Inside a) :
    ∃ i, i < hostWords ∧ addr i = cell a ∧ addr i + a%8 = a := by
  refine ⟨(a-hostBase)/8,?_⟩
  unfold Inside hostBase hostWords at h
  unfold addr hostBase hostWords cell
  omega

theorem Isolated.page (h : Isolated s) : LinuxPort.Hit 0x10013000 false s := by
  refine ⟨h.user,0x10013000+70,?_,rfl,?_,rfl⟩
  · rw [h.pages]; rfl
  · simp [X86.allowed,h.user,h.keys,X86.uBit]

theorem Isolated.hit (h : Isolated s) (inside : Inside a) (wr : Bool) :
    LinuxPack.Hit a a wr s := by
  unfold Inside hostBase hostWords at inside
  let entry := a/4096 * 4096 + 70
  have bit : X86.dBit entry = true ∧ X86.wBit entry = true ∧ X86.uBit entry = true := by
    simp only [entry,X86.dBit,X86.wBit,X86.uBit,decide_eq_true_eq]
    omega
  refine ⟨by unfold X86.KBASE; omega,h.user,entry,?_,by rw [bit.1,Bool.or_true],?_,?_⟩
  · rw [h.pages,X86.look,table,ite_eq_left (by unfold X86.vpn; omega)]; rfl
  · simp [X86.allowed,h.user,h.keys,bit.2.1,bit.2.2]
  · rw [X86.fr,X86.nextBase,Nat.mod_eq_of_lt (by unfold entry; omega)]
    unfold entry; omega

theorem Isolated.denied (h : Isolated s) (outside : ¬Inside a) (wr : Bool) :
    (X86.xlate s a wr).1 = none := by
  have entry : X86.look s.tlb (X86.pcid s) (X86.vpn a) = some 64 := by
    unfold Inside hostBase hostWords at outside
    rw [h.pages,X86.look,table,ite_eq_right (by unfold X86.vpn; omega)]
  have deny : X86.allowed s wr (X86.wBit 64) (X86.uBit 64) (X86.pkOf 64) = false := by
    simp [X86.allowed,h.user,X86.uBit]
  simp [X86.xlate,h.user,X86.hitOk,entry,show X86.dBit 64 = true from rfl,deny]

/-- In particular a cached read or write that retired cannot have used
the direct map, a page-table walk or a supervisor-only translation. -/
theorem Isolated.inside (h : Isolated s) (ok : (X86.xlate s a wr).1 ≠ none) : Inside a :=
  Classical.byContradiction (fun outside => ok (h.denied outside wr))

def identity : LinuxPack.Layout :=
  ⟨id,fun a => by change cell a % 8 = 0; unfold cell; omega,fun h => h⟩

theorem identity_ptr (a : Nat) : identity.ptr a = a := by
  change cell a + a%8 = a
  unfold cell; omega

theorem Isolated.mapped {x : XSt} {base n len : Nat} (h : Isolated x.m)
    (span : base+n ≤ hostWords) (size : len ≤ 8*n) :
    LinuxPack.Mapped identity x (addr base) len wr := by
  intro i hi
  rw [identity_ptr]
  apply h.hit
  unfold Inside hostBase addr; omega

end FormLang.Stage2.HostPort.Pack
