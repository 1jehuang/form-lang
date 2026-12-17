import FormLang.Stage2.HostPortRel
import FormLang.Stage2.HostPortStoreBytes

/-!
# Physical meaning of a returning service event

`Request` is measured *after* CALL, at the dispatch entry. `Effect` ends
*before* the service RET. The service relation supplies the behavior between
those points, not any caller instruction, return address, register bank,
or caller control successor. Agreement is on mapped words only. A bounded
reply always has a byte-level realization, even with scattered translations.
This is an interface to an external service, not a claim that the kernel,
pack loop, logger or nested module implements an arbitrary relation.
-/
namespace FormLang.Stage2.HostPort
open Artifact (Bytes)
open Hardware MemoryAccess LinuxSeed
open LinuxExec (State bank returnIP)
open SimdGuest.Host (lower)

structure Request (bs : Bytes) (w : Window) (ev : Event) (ip : Nat) (x : State) : Prop where
  site : Site bs ip
  ram : Mapped w x.mem ev.before
  issued : ev.before 9999 = ev.command
  rax : (x.reg .rax).toNat = 9999
  rdx : (x.reg .rdx).toNat = ev.command
  cf : x.cf = false
  zf : x.zf = true
  df : x.df = false
  bp : (x.reg .rbp).toNat = w.sp + 8 + 96
  base : (x.reg .r15).toNat = hostBase
  limit : (x.reg .r14).toNat = hostWords
  sp : (x.reg .rsp).toNat = w.sp-8
  resume : w.word x.mem (w.sp-8) = imageBase + (ip+36)
  outer : w.word x.mem w.sp = imageBase + returnIP

/-- Service-internal scratch registers, flags, host RAM and the private
deeper stack are not framed. All caller homes and both return words are. -/
structure Effect (w : Window) (x : State) (ev : Event) (y : State) : Prop where
  ram : Mapped w y.mem ev.after
  keep : ∀ r, Live r → y.reg r = x.reg r
  sp : y.reg .rsp = x.reg .rsp
  df : y.df = false
  frame : ∀ p, OffRAM w p → ¬Private w p → y.mem p = x.mem p

variable {w : Window} {bs : Bytes} {ip i n : Nat} {ev : Event} {x y : State}

/-- The body can load any of the saved logical arguments through real read
translation, including command word 9999 and every upper-half guest word. -/
theorem Request.load (h : Request bs w ev ip x) (hi : i < hostWords) :
    MemoryAccess.load w.env x.mem (lower i) 8 = .ok (ev.before i) := by
  rw [MemoryAccess.load, fullRead w hi, ← h.ram i hi]; rfl

theorem Request.pushed (h : Request bs w ev ip x) (stack : Stack w) :
    MemoryAccess.load w.env x.mem (x.reg .rsp).toNat 8 = .ok (imageBase + (ip+36)) := by
  rw [h.sp,MemoryAccess.load,stack.read,← h.resume]; rfl

theorem Effect.load (h : Effect w x ev y) (hi : i < hostWords) :
    MemoryAccess.load w.env y.mem (lower i) 8 = .ok (ev.after i) := by
  rw [MemoryAccess.load, fullRead w hi, ← h.ram i hi]; rfl

theorem Effect.bank (h : Effect w x ev y) (hr : i ≤ 26) :
    w.word y.mem (bank w.sp i) = w.word x.mem (bank w.sp i) := by
  apply word_eq
  exact fun p hp => h.frame p (fun _ ha => fullBank w ha hr p hp) (fun pr => pr.2.2.2 i hr hp)

theorem Effect.resume (h : Effect w x ev y) (stack : Stack w) :
    w.word y.mem (w.sp-8) = w.word x.mem (w.sp-8) := by
  apply word_eq
  exact fun p hp => h.frame p (fun _ ha mem => stack.ram _ ha p mem hp) (fun pr => pr.2.2.1 hp)

theorem Effect.outer (h : Effect w x ev y) : w.word y.mem w.sp = w.word x.mem w.sp := by
  apply word_eq
  exact fun p hp => h.frame p (fun _ ha => fullStack w ha p hp) (fun pr => pr.2.1 hp)

/-- Construct the physical realization by induction on the number of
mapped words, using exactly the physical byte destinations of each store.
This lemma does not enumerate the arena during elaboration. -/
private theorem realize (w : Window) (m : Ram) (bound : n ≤ hostWords) {data : Nat → Nat}
    (fits : Bounded data) :
    ∃ m', (∀ i, i < n → w.word m' (lower i) = data i) ∧ ∀ p, OffRAM w p → m' p = m p := by
  induction n with
  | zero => exact ⟨m,fun _ h => (Nat.not_lt_zero _ h).elim,fun _ _ => rfl⟩
  | succ n ih =>
    have hn : n < hostWords := bound
    obtain ⟨prev,words,frame⟩ := ih (Nat.le_of_lt hn)
    refine ⟨w.put prev (lower n) (data n),?_,?_⟩
    · intro i hi
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt | rfl
      · exact (w.disjoint (fullApart w hn (Nat.lt_trans lt hn) (Nat.ne_of_lt lt)) _ _).trans (words _ lt)
      · exact fullPut w hn _ _ (fits _ hn)
    · exact fun p hp => (encode_frame _ _ _ _ (hp n hn)).trans (frame p hp)

theorem Effect.exists_iff (w : Window) (x : State) (ev : Event) :
    (∃ y, Effect w x ev y) ↔ Bounded ev.after := by
  constructor
  · rintro ⟨_,h⟩; exact h.ram.bounded
  · intro fits
    obtain ⟨m,ram,frame⟩ := realize w x.mem (Nat.le_refl _) fits
    exact ⟨{x with mem := m, df := false},ram,fun _ _ => rfl,rfl,rfl,fun p hp _ => frame p hp⟩

end FormLang.Stage2.HostPort
