import FormLang.Stage2.LinuxExecRun

/-!
# Actual slot-37 host address space

`invoke` selects the guest base only below module 20. At 37, R15 and R14
still denote the whole host arena. We use `LinuxExec.Window` for the stack
and upper half, extending its translation requirements to the lower host
half. A proof confined to that lower half leaves all physical bytes of the
reservation compiler's upper guest RAM unchanged, even for a noncontiguous
translation. No alignment of the private CALL frame is needed.
-/
namespace FormLang.Stage2.SimdGuest.Host
open Hardware Hardware.MemoryAccess LinuxSeed
open LinuxExec (State bank bankDisp returnIP)

def lower (a : Nat) := hostBase + 8*a

/-- The host map is in addition to, not an alias of, the guest map. -/
structure Window extends LinuxExec.Window where
  lowRead : ∀ a, a < guestWords → resolve env .read (lower a) 8 = .ok (ps (lower a))
  lowWrite : ∀ a, a < guestWords → resolve env .write (lower a) 8 = .ok (ps (lower a))
  lowDistinct : ∀ a, a < guestWords → (ps (lower a)).Nodup
  lowApart : ∀ a b, a < guestWords → b < guestWords → b ≠ a →
    ∀ p ∈ ps (lower b), p ∉ ps (lower a)
  separate : ∀ a b, a < guestWords → LinuxExec.Owned sp b ∨ b = sp →
    ∀ p ∈ ps b, p ∉ ps (lower a)

variable {w : Window} {initial x y : State} {s : Isa.MSt} {a b r : Nat}

namespace Window

def Outside (w : Window) (p : Nat) :=
  (∀ r, r ≤ 26 → p ∉ w.ps (bank w.sp r)) ∧ (∀ a, a < guestWords → p ∉ w.ps (lower a))

theorem upstairs (w : Window) (ha : a < guestWords) {p : Nat}
    (mem : p ∈ w.ps (LinuxExec.arena a)) : w.Outside p :=
  ⟨fun _ hr => w.apart _ _ (.reg hr) (.inl (.ram ha)) (w.bank_ne_arena ha).symm _ mem,
    fun _ hb => w.separate _ _ hb (.inl (.ram ha)) _ mem⟩

theorem lowLength (w : Window) (ha : a < guestWords) : (w.ps (lower a)).length = 8 :=
  ((resolve_ok_iff ..).mp (w.lowRead a ha)).1

private theorem bounded (m : Ram) (ps : List Nat) : MemoryAccess.decode m ps < 256^ps.length := by
  induction ps with
  | nil => exact Nat.zero_lt_succ 0
  | cons p ps ih =>
    rw [MemoryAccess.decode, List.length_cons, Nat.pow_succ']
    have := (m p).toNat_lt; omega

theorem lowWord (w : Window) (ha : a < guestWords) (m : Ram) : w.word m (lower a) < 2^64 := by
  have lt := bounded m (w.ps (lower a))
  rw [w.lowLength ha] at lt
  exact lt

theorem lowPut (w : Window) (ha : a < guestWords) (m : Ram) (v : UInt64) :
    w.word (w.put m (lower a) v.toNat) (lower a) = v.toNat := by
  rw [LinuxExec.Window.word, LinuxExec.Window.put,
    YmmMemory.decode_encode _ _ _ (w.lowDistinct a ha), w.lowLength ha,
    Nat.mod_eq_of_lt v.toNat_lt]

theorem disjoint (w : Window) (sep : ∀ p ∈ w.ps b, p ∉ w.ps a) (m : Ram) (v : Nat) :
    w.word (w.put m a v) b = w.word m b := by
  unfold LinuxExec.Window.word
  generalize w.ps b = ps at sep ⊢
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [List.forall_mem_cons] at sep
    rw [MemoryAccess.decode, MemoryAccess.decode, ih sep.2, LinuxExec.Window.put,
      encode_frame _ _ _ _ sep.1]

end Window

structure Entry (w : Window) (x : State) : Prop where
  sp : (x.reg .rsp).toNat = w.sp
  bp : (x.reg .rbp).toNat = w.sp + 8 + 96
  base : (x.reg .r15).toNat = hostBase
  limit : (x.reg .r14).toNat = hostWords
  df : x.df = false
  ret : w.word x.mem w.sp = imageBase + returnIP

/-- A view onto the **lower** half, not LinuxExec.view's guest cells. -/
def view (w : Window) (x : State) : Isa.MSt :=
  ⟨fun r => w.word x.mem (bank w.sp r), fun a => w.word x.mem (lower a)⟩

structure Rel (w : Window) (initial : State) (s : Isa.MSt) (x : State) : Prop extends Entry w x where
  regs : ∀ r, r ≤ 26 → w.word x.mem (bank w.sp r) = s.regs r
  ram : ∀ a, a < guestWords → w.word x.mem (lower a) = s.mem a
  keep : ∀ q, q ≠ .rax → q ≠ .rdx → x.reg q = initial.reg q
  frame : ∀ p, w.Outside p → x.mem p = initial.mem p

theorem Entry.rel (h : Entry w x) : Rel w x (view w x) x :=
  ⟨h, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩

theorem Entry.address (h : Entry w x) (hr : r ≤ 26) : x.bp (bankDisp r) = bank w.sp r := by
  have bound := w.canonical
  have effect := (disp_bank hr).1
  rw [State.bp, h.bp, LinuxExec.signed8, LinuxExec.bankDisp_nat, bank]
  omega

theorem Entry.index (h : Entry w x) (eq : (x.reg .rax).toNat = a)
    (ha : a < guestWords) : x.sib = lower a := by
  rw [State.sib, h.base, eq, lower, Nat.mod_eq_of_lt]
  unfold guestWords at ha
  unfold hostBase; omega

namespace Rel

theorem word (h : Rel w initial s x) (hr : r ≤ 26) : s.regs r < 2^64 := by
  rw [← h.regs r hr]; exact w.word_lt (.reg hr) _

theorem mword (h : Rel w initial s x) (ha : a < guestWords) : s.mem a < 2^64 := by
  rw [← h.ram a ha]; exact w.lowWord ha _

theorem read (h : Rel w initial s x) (hr : r ≤ 26) :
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

theorem save (h : Rel w initial s x) (hr : r ≤ 26) (v : UInt64) :
    Rel w initial {s with regs := Isa.upd s.regs r v.toNat}
      {x with mem := w.put x.mem (bank w.sp r) v.toNat} := by
  refine ⟨⟨h.sp,h.bp,h.base,h.limit,h.df,?_⟩,?_,?_,h.keep,?_⟩
  · exact (w.other (.reg hr) (.inr rfl) (w.below (.reg hr)) _ _).trans h.ret
  · intro q hq
    by_cases same : q = r
    · subst q; exact (w.word_put (.reg hr) _ v).trans (ite_eq_left rfl).symm
    · refine (w.other (.reg hr) (.inl (.reg hq)) ?_ _ _).trans ((h.regs q hq).trans (ite_eq_right same).symm)
      unfold bank; omega
  · intro a ha
    exact (w.disjoint (fun p lo hi => w.separate _ _ ha (.inl (.reg hr)) p hi lo) _ _).trans (h.ram a ha)
  · intro p hp
    exact (encode_frame _ _ _ _ (hp.1 r hr)).trans (h.frame p hp)

theorem put (h : Rel w initial s x) (ha : a < guestWords) (v : UInt64) :
    Rel w initial {s with mem := Isa.upd s.mem a v.toNat}
      {x with mem := w.put x.mem (lower a) v.toNat} := by
  refine ⟨⟨h.sp,h.bp,h.base,h.limit,h.df,?_⟩,?_,?_,h.keep,?_⟩
  · exact (w.disjoint (w.separate _ _ ha (.inr rfl)) _ _).trans h.ret
  · intro r hr
    exact (w.disjoint (w.separate _ _ ha (.inl (.reg hr))) _ _).trans (h.regs r hr)
  · intro b hb
    by_cases same : b = a
    · subst b; exact (w.lowPut ha _ v).trans (ite_eq_left rfl).symm
    · exact (w.disjoint (w.lowApart _ _ ha hb same) _ _).trans ((h.ram b hb).trans (ite_eq_right same).symm)
  · intro p hp
    exact (encode_frame _ _ _ _ (hp.2 a ha)).trans (h.frame p hp)

end Rel

/-- Through the actual near RET. Upper-half cells survive, in addition to
physical memory outside both the host arena and the bank. -/
structure Returned (w : Window) (initial : State) (s : Isa.MSt) (x : State) (start : Nat) : Prop where
  regs : ∀ r, r ≤ 26 → w.word x.mem (bank w.sp r) = s.regs r
  ram : ∀ a, a < guestWords → (view w x).mem a = s.mem a
  frame : ∀ p, w.Outside p → x.mem p = initial.mem p
  back : SysVLeaf.returned (initial.sys start) (x.sys returnIP) (UInt64.ofNat (imageBase + returnIP))
  keep : ∀ r, r ≠ .rax → r ≠ .rdx → r ≠ .rsp → x.reg r = initial.reg r

theorem Returned.upper {start : Nat} (ret : Returned w initial s x start) (ha : a < guestWords) :
    (LinuxExec.view w.toWindow x).mem a = (LinuxExec.view w.toWindow initial).mem a := by
  change MemoryAccess.decode _ (w.ps (LinuxExec.arena a)) = MemoryAccess.decode _ _
  have eq : ∀ p ∈ w.ps (LinuxExec.arena a), x.mem p = initial.mem p :=
    fun _ hp => ret.frame _ (w.upstairs ha hp)
  generalize w.ps (LinuxExec.arena a) = ps at eq ⊢
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [List.forall_mem_cons] at eq
    rw [MemoryAccess.decode, MemoryAccess.decode, eq.1, ih eq.2]

theorem Rel.returned (h : Rel w initial s x) (start : Nat) :
    Returned w initial s (x.set .rsp (x.reg .rsp + 8)) start := by
  have keep : ∀ r, r ≠ .rax → r ≠ .rdx → r ≠ .rsp →
      (x.set .rsp (x.reg .rsp + 8)).reg r = initial.reg r := by
    intro r a d p
    exact (ite_eq_right p).trans (h.keep r a d)
  refine ⟨h.regs,h.ram,h.frame,⟨?_,?_,rfl,h.df⟩,keep⟩
  · intro r saved
    apply keep r <;> intro eq <;> subst r <;> simp [SysVLeaf.saved] at saved
  · exact congrArg (· + 8) (h.keep .rsp (by decide) (by decide))

end FormLang.Stage2.SimdGuest.Host
