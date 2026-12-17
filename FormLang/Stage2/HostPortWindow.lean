import FormLang.Stage2.HostPortContract
import FormLang.Stage2.SimdGuestPaths

/-!
# The complete host arena and the nested CALL slot

Reuse slot 37's mapped window, not its restriction to lower-half reads and
writes. For each host index in the upper half, `lower` is *the very same*
address as `LinuxExec.arena`. Translation may scatter even one word across
physical memory. Nothing here assumes contiguous physical pages.
-/
namespace FormLang.Stage2.HostPort
open Hardware MemoryAccess LinuxSeed
open LinuxExec (State bank bankDisp arena returnIP)
open SimdGuest.Host (lower)

abbrev Window := SimdGuest.Host.Window
abbrev Entry := SimdGuest.Host.Entry
abbrev view := SimdGuest.Host.view

/-- `invoke`'s own return address is at `sp`. The *second* return address
is pushed by the actual `call dispatch` below it. -/
structure Stack (w : Window) : Prop where
  room : hostBase + 8*hostWords ≤ w.sp - 8
  read : resolve w.env .read (w.sp-8) 8 = .ok (w.ps (w.sp-8))
  write : resolve w.env .write (w.sp-8) 8 = .ok (w.ps (w.sp-8))
  distinct : (w.ps (w.sp-8)).Nodup
  stack : ∀ p ∈ w.ps w.sp, p ∉ w.ps (w.sp-8)
  bank : ∀ r, r ≤ 26 → ∀ p ∈ w.ps (bank w.sp r), p ∉ w.ps (w.sp-8)
  ram : ∀ a, a < hostWords → ∀ p ∈ w.ps (lower a), p ∉ w.ps (w.sp-8)

variable {w : Window} {a b r p : Nat}

/-- Byte addressability of the very same upper guest arena, including
its last word, not a second unrelated abstract array. -/
theorem upper (i : Nat) : lower (guestWords+i) = arena i := by
  unfold lower guestWords arena hostBase guestBase; omega

private theorem halves (ha : a < hostWords) :
    a < guestWords ∨ ∃ i, i < guestWords ∧ a = guestWords+i := by
  unfold hostWords guestWords at *
  by_cases low : a < 16777216
  · exact .inl low
  · exact .inr ⟨a-16777216,by omega,by omega⟩

theorem fullRead (w : Window) (ha : a < hostWords) :
    resolve w.env .read (lower a) 8 = .ok (w.ps (lower a)) := by
  rcases halves ha with lo | ⟨i,hi,rfl⟩
  · exact w.lowRead a lo
  · rw [upper]; exact w.read _ (.inl (.ram hi))

theorem fullWrite (w : Window) (ha : a < hostWords) :
    resolve w.env .write (lower a) 8 = .ok (w.ps (lower a)) := by
  rcases halves ha with lo | ⟨i,hi,rfl⟩
  · exact w.lowWrite a lo
  · rw [upper]; exact w.write _ (.ram hi)

theorem fullLength (w : Window) (ha : a < hostWords) : (w.ps (lower a)).length = 8 :=
  ((resolve_ok_iff ..).mp (fullRead w ha)).1

theorem fullDistinct (w : Window) (ha : a < hostWords) : (w.ps (lower a)).Nodup := by
  rcases halves ha with lo | ⟨i,hi,rfl⟩
  · exact w.lowDistinct a lo
  · rw [upper]; exact w.distinct _ (.ram hi)

theorem fullApart (w : Window) (ha : a < hostWords) (hb : b < hostWords) (diff : b ≠ a) :
    ∀ p ∈ w.ps (lower b), p ∉ w.ps (lower a) := by
  rcases halves ha with lo | ⟨i,hi,rfl⟩ <;> rcases halves hb with low | ⟨j,hj,rfl⟩
  · exact w.lowApart _ _ lo low diff
  · rw [upper]; exact w.separate _ _ lo (.inl (.ram hj))
  · rw [upper]; exact fun p ml mh => w.separate _ _ low (.inl (.ram hi)) p mh ml
  · rw [upper,upper]
    exact w.apart _ _ (.ram hi) (.inl (.ram hj)) (by unfold arena; omega)

theorem fullStack (w : Window) (ha : a < hostWords) :
    ∀ p ∈ w.ps w.sp, p ∉ w.ps (lower a) := by
  rcases halves ha with lo | ⟨i,hi,rfl⟩
  · exact w.separate _ _ lo (.inr rfl)
  · rw [upper]; exact w.apart _ _ (.ram hi) (.inr rfl) (w.below (.ram hi))

theorem fullBank (w : Window) (ha : a < hostWords) (hr : r ≤ 26) :
    ∀ p ∈ w.ps (bank w.sp r), p ∉ w.ps (lower a) := by
  rcases halves ha with lo | ⟨i,hi,rfl⟩
  · exact w.separate _ _ lo (.inl (.reg hr))
  · rw [upper]; exact w.apart _ _ (.ram hi) (.inl (.reg hr)) (w.bank_ne_arena hi)

theorem fullWord (w : Window) (ha : a < hostWords) (m : Ram) : w.word m (lower a) < 2^64 := by
  rcases halves ha with lo | ⟨i,hi,rfl⟩
  · exact w.lowWord lo _
  · rw [upper]; exact w.word_lt (.ram hi) _

theorem fullPut (w : Window) (ha : a < hostWords) (m : Ram) (v : Nat) (small : v < 2^64) :
    w.word (w.put m (lower a) v) (lower a) = v := by
  rw [LinuxExec.Window.word,LinuxExec.Window.put,YmmMemory.decode_encode _ _ _ (fullDistinct w ha),
    fullLength w ha,Nat.mod_eq_of_lt small]

theorem index {x : State} (h : Entry w x) (eq : (x.reg .rax).toNat = a) (ha : a < hostWords) :
    x.sib = lower a := by
  rw [State.sib,h.base,eq,lower,Nat.mod_eq_of_lt]
  unfold hostWords at ha
  unfold hostBase; omega

theorem view_upper (w : Window) (x : State) (i : Nat) :
    (view w x).mem (guestWords+i) = (LinuxExec.view w.toWindow x).mem i := by
  change w.word _ (lower _) = w.word _ (arena i)
  rw [upper]

theorem view_fits (w : Window) (x : State) {n : Nat} (homes : n ≤ 26) :
    Fits (NamedScalar.view n (view w x)) :=
  ⟨fun r => w.word_lt (.reg (by change r.val ≤ 26; omega)) _, fun _ ha => fullWord w ha _⟩

/-- `Private` permits stack use by nested `invoke` or log commands only
below the pushed return address. No live caller slot may alias a permitted
scratch byte. This describes the allowed frame, not a demand to map it all. -/
def Private (w : Window) (p : Nat) : Prop :=
  (∃ a, hostBase + 8*hostWords ≤ a ∧ a < w.sp-8 ∧ check w.env .write a = .ok p) ∧
  p ∉ w.ps w.sp ∧ p ∉ w.ps (w.sp-8) ∧ ∀ r, r ≤ 26 → p ∉ w.ps (bank w.sp r)

def OffRAM (w : Window) (p : Nat) : Prop := ∀ a, a < hostWords → p ∉ w.ps (lower a)

/-- Outside host words, the caller bank, the CALL slot and deeper private
stack bytes. This includes the outer return slot. -/
structure Outside (w : Window) (p : Nat) : Prop where
  ram : OffRAM w p
  bank : ∀ r, r ≤ 26 → p ∉ w.ps (bank w.sp r)
  slot : p ∉ w.ps (w.sp-8)
  deep : ¬Private w p

theorem Outside.host (h : Outside w p) : w.Outside p :=
  ⟨h.bank,fun _ ha => h.ram _ (Nat.lt_trans ha (by decide))⟩

theorem Stack.caller (h : Stack w) (hp : p ∈ w.ps w.sp) : Outside w p :=
  ⟨fun _ ha => fullStack w ha p hp,
    fun _ hr => w.apart _ _ (.reg hr) (.inr rfl) (w.below (.reg hr)) p hp,
    h.stack p hp,fun pr => pr.2.1 hp⟩

theorem word_eq {a : Nat} {x y : Ram} (same : ∀ p ∈ w.ps a, x p = y p) : w.word x a = w.word y a := by
  unfold LinuxExec.Window.word
  generalize w.ps a = ps at same ⊢
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [List.forall_mem_cons] at same
    rw [MemoryAccess.decode,MemoryAccess.decode,same.1,ih same.2]

end FormLang.Stage2.HostPort
