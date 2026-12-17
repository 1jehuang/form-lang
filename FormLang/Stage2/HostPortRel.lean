import FormLang.Stage2.HostPortWindow

/-!
# Physical invariant for a returning host program

The ordinary scalar paths preserve more registers than a host service.
In particular dispatch uses RBX for the command-page pointer and the entry
table. This is `invoke`'s private ABI, **not** a SysV leaf preservation
claim. The caller owns the full arena, all 27 homes and no other live byte.
-/
namespace FormLang.Stage2.HostPort
open Hardware MemoryAccess LinuxSeed
open LinuxExec (State bank)
open SimdGuest.Host (lower)
open SysVLeaf (Gpr)

def Mapped (w : Window) (m : Ram) (data : Nat → Nat) : Prop :=
  ∀ a, a < hostWords → w.word m (lower a) = data a

/-- Live across dispatch, in addition to the separately tracked RSP and DF. -/
def Live (r : Gpr) : Prop := r = .rbp ∨ r = .r12 ∨ r = .r13 ∨ r = .r14 ∨ r = .r15

structure Rel (w : Window) (initial : State) (s : Isa.MSt) (x : State) : Prop extends Entry w x where
  regs : ∀ r, r ≤ 26 → w.word x.mem (bank w.sp r) = s.regs r
  ram : Mapped w x.mem s.mem
  keep : ∀ r, Live r → x.reg r = initial.reg r
  frame : ∀ p, Outside w p → x.mem p = initial.mem p

variable {w : Window} {initial x y : State} {s t : Isa.MSt} {a b r n : Nat}

theorem Mapped.bounded {m data} (h : Mapped w m data) : Bounded data := by
  intro i hi
  rw [← h i hi]; exact fullWord w hi m

theorem initial_rel (entry : Entry w x) : Rel w x (view w x) x :=
  ⟨entry,fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl⟩

namespace Rel

theorem localRel (h : Rel w initial s x) : SimdGuest.Host.Rel w x s x :=
  ⟨h.toEntry,h.regs,fun _ ha => h.ram _ (Nat.lt_trans ha (by decide)),
    fun _ _ _ => rfl,fun _ _ => rfl⟩

/-- The local bank-only blocks also frame the upper host half, by their
physical frame. No global restriction on a store address is needed. -/
theorem follow (h : Rel w initial s x) (post : SimdGuest.Host.Rel w x t y)
    (mem : t.mem = s.mem) : Rel w initial t y := by
  refine ⟨post.toEntry,post.regs,?_,?_,fun p hp => (post.frame p hp.host).trans (h.frame p hp)⟩
  · intro a ha
    by_cases lo : a < guestWords
    · exact post.ram a lo
    have above : ∃ i, i < guestWords ∧ a = guestWords+i := by
      unfold guestWords hostWords at *
      exact ⟨a-16777216,by omega,by omega⟩
    rw [mem,← h.ram _ ha]
    obtain ⟨i,hi,rfl⟩ := above
    rw [upper]
    exact word_eq (w := w) (fun p hp => post.frame p (w.upstairs hi hp))
  · intro r live
    have ne : r ≠ .rax ∧ r ≠ .rdx := by
      rcases live with rfl | rfl | rfl | rfl | rfl <;> decide
    exact (post.keep r ne.1 ne.2).trans (h.keep r live)

theorem scratch (h : Rel w initial s x) (mem : y.mem = x.mem) (df : y.df = x.df)
    (keep : ∀ q, q ≠ .rax → q ≠ .rdx → y.reg q = x.reg q) : Rel w initial s y :=
  h.follow (h.localRel.scratch mem df keep) rfl

theorem put (h : Rel w initial s x) (ha : a < hostWords) (v : UInt64) :
    Rel w initial {s with mem := Isa.upd s.mem a v.toNat}
      {x with mem := w.put x.mem (lower a) v.toNat} := by
  refine ⟨⟨h.sp,h.bp,h.base,h.limit,h.df,?_⟩,?_,?_,h.keep,?_⟩
  · exact (w.disjoint (fullStack w ha) _ _).trans h.ret
  · intro r hr
    exact (w.disjoint (fullBank w ha hr) _ _).trans (h.regs r hr)
  · intro b hb
    by_cases same : b = a
    · subst b; exact (fullPut w ha _ _ v.toNat_lt).trans (ite_eq_left rfl).symm
    · exact (w.disjoint (fullApart w ha hb same) _ _).trans ((h.ram b hb).trans (ite_eq_right same).symm)
  · intro p hp
    exact (encode_frame _ _ _ _ (hp.ram a ha)).trans (h.frame p hp)

end Rel

/-- After the outer RET. The result is over named registers, not additional
unobservable scratch homes. The memory projection covers both arenas. -/
structure Returned (w : Window) (initial : State) (out : NamedScalar.State n) (y : State) : Prop where
  regs : ∀ r : Fin n, w.word y.mem (bank w.sp r.val) = out.regs r
  ram : Mapped w y.mem out.mem
  keep : ∀ r, Live r → y.reg r = initial.reg r
  frame : ∀ p, Outside w p → y.mem p = initial.mem p
  sp : y.reg .rsp = initial.reg .rsp + 8
  df : y.df = false
  ret : w.word y.mem w.sp = imageBase + LinuxExec.returnIP

theorem Rel.returned (h : Rel w initial s x) (entry : Entry w initial) (homes : n ≤ 26)
    {out : NamedScalar.State n} (result : NamedScalar.view n s = out) :
    Returned w initial out (x.set .rsp (x.reg .rsp + 8)) := by
  subst out
  refine ⟨fun i => h.regs i.val (by omega),h.ram,?_,h.frame,?_,h.df,h.ret⟩
  · intro r live
    have diff : r ≠ .rsp := by rcases live with rfl | rfl | rfl | rfl | rfl <;> decide
    exact (ite_eq_right diff).trans (h.keep r live)
  · have same : x.reg .rsp = initial.reg .rsp := UInt64.toNat_inj.mp (h.sp.trans entry.sp.symm)
    exact congrArg (· + 8) same

theorem Returned.upper {out : NamedScalar.State n} (h : Returned w initial out y) (ha : a < guestWords) :
    (LinuxExec.view w.toWindow y).mem a = out.mem (guestWords+a) := by
  rw [← view_upper]
  exact h.ram _ (by unfold guestWords hostWords at *; omega)

end FormLang.Stage2.HostPort
