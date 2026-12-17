import FormLang.Stage2.SimdGuest

/-!
# The reservation, SIMD call and overwrite share one physical RAM

The counted copies and re-entry are state constructions, not fetched
instructions of compile.form or of the dispatch stub. Slot 7 and slot 37
are fetched executions. The simulated caller keeps the mapping and stack
slot, clears the private bank, changes the arena registers, stages into
the lower half and reads the result back from that same half. In particular
we need no second arbitrary compiler image after RET.
-/
namespace FormLang.Stage2.ProofVector
open Hardware MemoryAccess LinuxSeed LinuxExec
open ProofDriver (Same RAM)
open Artifact (Bytes)

variable {w : Window} {x y : State} {a : Nat} {xs : List Nat}

private theorem agree_word {m n : Ram} (h : ∀ p ∈ w.ps a, m p = n p) :
    w.word m a = w.word n a := by
  unfold Window.word
  generalize w.ps a = ps at h ⊢
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [List.forall_mem_cons] at h
    rw [MemoryAccess.decode,MemoryAccess.decode,h.1,ih h.2]

/-- Zero the 27 register slots, not the return word or either arena. -/
def clearBank (w : Window) (m : Ram) : Nat → Ram
  | 0 => m
  | r+1 => w.put (clearBank w m r) (bank w.sp r) 0

theorem clearBank_frame (w : Window) (m : Ram) {r : Nat} (lim : r ≤ 27)
    (atWord : Owned w.sp a ∨ a = w.sp) (sep : ∀ i < r, a ≠ bank w.sp i) :
    w.word (clearBank w m r) a = w.word m a := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [clearBank,w.other (.reg (by omega)) atWord (sep r (by omega)),ih (by omega)]
    exact fun i lt => sep i (by omega)

theorem clearBank_zero (w : Window) (m : Ram) {r i : Nat} (lim : r ≤ 27) (hi : i < r) :
    w.word (clearBank w m r) (bank w.sp i) = 0 := by
  induction r with
  | zero => omega
  | succ r ih =>
    rw [clearBank]
    by_cases eq : i = r
    · subst i
      exact w.word_put (.reg (by omega)) _ (0 : UInt64)
    · rw [w.other (.reg (by omega)) (.inl (.reg (by omega))) (by unfold bank; omega)]
      exact ih (by omega) (by omega)

/-- Same private CALL frame for a sibling invocation. Flags not read on
entry have no significance here. -/
def reenter (w : Window) (x y : State) : State :=
  { ((x.set .r15 hostBase.toUInt64).set .r14 hostWords.toUInt64) with mem := clearBank w y.mem 27 }

theorem reenter_upper (w : Window) (x y : State) :
    Same (view w (reenter w x y)).mem (view w y).mem :=
  fun _ ha => clearBank_frame _ _ (by decide) (.inl (.ram ha)) fun _ _ => (w.bank_ne_arena ha).symm

theorem reenter_entry {v : SimdGuest.Host.Window} {s start}
    (entry : Entry v.toWindow x) (ret : Returned v.toWindow x s y start) :
    SimdGuest.Host.Entry v (reenter v.toWindow x y) := by
  refine ⟨entry.sp,entry.bp,rfl,rfl,entry.df,?_⟩
  change v.word (clearBank v.toWindow y.mem 27) v.sp = _
  rw [clearBank_frame _ _ (by decide) (.inr rfl) (fun _ _ => by unfold bank; omega)]
  refine (agree_word ?_).trans entry.ret
  intro p hit
  exact ret.frame p fun b own => v.apart _ _ own (.inr rfl) (v.below own) _ hit


variable {v : SimdGuest.Host.Window} {z : State}

theorem stage_lower (v : SimdGuest.Host.Window) (z : State) (room : a + xs.length ≤ guestWords) :
    Same (SimdGuest.Host.view v (stage v.toWindow z a xs)).mem (SimdGuest.Host.view v z).mem := by
  intro i hi
  induction xs generalizing a with
  | nil => rfl
  | cons h t ih =>
    rw [List.length_cons] at room
    refine Eq.trans ?_ (ih (a := a+1) (by omega))
    apply agree_word
    intro p hit
    refine encode_frame _ _ _ _ ?_
    intro mem
    exact v.separate _ _ hi (.inl (.ram (by omega))) _ mem hit

private theorem stage_at (w : Window) (x : State) (room : a + xs.length ≤ guestWords)
    (fits : ∀ n ∈ xs, n < 2^64) (i : Nat) (hi : i < guestWords) :
    (view w (stage w x a xs)).mem i =
      if i < a then (view w x).mem i else xs[i-a]?.getD ((view w x).mem i) := by
  induction xs generalizing a with
  | nil => simp [stage]
  | cons h t ih =>
    rw [List.length_cons] at room
    rw [List.forall_mem_cons] at fits
    rw [stage]
    by_cases eq : i = a
    · subst i
      rw [ite_eq_right (by omega),Nat.sub_self]
      change w.word (w.put _ (arena a) _) (arena a) = h
      rw [w.word_put (.ram hi),UInt64.toNat_ofNat',Nat.mod_eq_of_lt fits.1]
    · have ne : arena i ≠ arena a := by unfold arena; omega
      refine (w.other (.ram (by omega)) (.inl (.ram hi)) ne _ _).trans ?_
      refine (ih (a := a+1) (by omega) fits.2).trans ?_
      by_cases lt : i < a
      · rw [ite_eq_left lt,ite_eq_left (by omega)]
      · rw [ite_eq_right (by omega),ite_eq_right lt,show i-a = i-(a+1)+1 by omega,
          List.getElem?_cons_succ]

theorem stage_patch (w : Window) (z : State) {m : RAM}
    (same : Same (view w z).mem m) (room : NativePass.payload + xs.length ≤ guestWords)
    (fits : ∀ n ∈ xs, n < 2^64) :
    Same (view w (stage w z NativePass.payload xs)).mem (overlay m xs) := by
  intro i hi
  rw [stage_at _ _ room fits i hi, overlay, same i hi]

/-- Install the packet in the lower half of the *same* machine. -/
theorem install_upper (v : SimdGuest.Host.Window) (x : State) (room : a + xs.length ≤ guestWords) :
    Same (view v.toWindow (SimdGuest.Host.install v x a xs)).mem (view v.toWindow x).mem := by
  intro i hi
  induction xs generalizing a x with
  | nil => rfl
  | cons h t ih =>
    rw [List.length_cons] at room
    rw [SimdGuest.Host.install]
    refine (ih _ (a := a+1) (by omega)).trans ?_
    exact v.disjoint (v.separate _ _ (by omega) (.inl (.ram hi))) _ _


open NativeBootstrap NativePublication
variable {m u : RAM} {file : Bytes} {n : Nat}

theorem candidate_extract (valid : HostFile.candidate m n = some file)
    (unsigned : NativeFileProtocol.Unsigned m) : NativeFileProtocol.extract m n = some file := by
  obtain ⟨form,elf,narrow,out⟩ := HostFile.candidate_exact.mp valid
  rw [NativeFileProtocol.extract_refines unsigned,ite_eq_left ⟨form,elf⟩]
  exact (Artifact.packElf_exact _ _).mpr ⟨narrow,out.symm⟩

theorem unsigned_view (w : Window) (x : State) : NativeFileProtocol.Unsigned (view w x).mem := by
  refine ⟨w.word_lt (.ram (by decide)) _,w.word_lt (.ram (by decide)) _,?_⟩
  intro i hi
  exact w.word_lt (.ram (by unfold NativeElf.base guestWords; omega)) _

theorem unsigned_overlay (unsigned : NativeFileProtocol.Unsigned m) (fits : ∀ n ∈ xs, n < 2^64) :
    NativeFileProtocol.Unsigned (overlay m xs) := by
  refine ⟨?_,?_,?_⟩
  · rw [outside (.inl (by decide))]; exact unsigned.1
  · rw [outside (.inl (by decide))]; exact unsigned.2.1
  intro i hi
  by_cases inside' : NativePass.payload ≤ NativeElf.base+i ∧ NativeElf.base+i < NativePass.payload+xs.length
  · have eq : NativeElf.base+i = NativePass.payload + (NativeElf.base+i-NativePass.payload) := by omega
    have lt : NativeElf.base+i-NativePass.payload < xs.length := by omega
    rw [eq,inside lt]; exact fits _ (List.getElem_mem _)
  rw [outside (by omega)]
  exact unsigned.2.2 i hi

theorem patch_narrow (valid : HostFile.candidate (overlay m xs) n = some file)
    (len : xs.length = (raw m).length) : ∀ n ∈ xs, n < 2^64 := by
  have narrow := (HostFile.candidate_exact.mp valid).2.2.1
  rw [narrowOK,rewritten len,List.forall_mem_append] at narrow
  exact fun _ h => Nat.lt_trans (narrow.2 _ h) (by decide)

/-- The actual transport may change bytes and unconstrained words outside
its arena. Neither cursor nor a single cell of the ELF may be substituted. -/
theorem candidate_same (same : Same u m) (valid : HostFile.candidate m n = some file) :
    HostFile.candidate u n = some file ∧ raw u = raw m := by
  obtain ⟨form,elf,narrow,out⟩ := HostFile.candidate_exact.mp valid
  have eq := same (NativeElf.base-1) (by decide)
  have span : count m ≤ 246784 := by
    have hi : m 5242879 ≤ 5489664 := elf.2
    change m 5242879 - 5242880 ≤ 246784
    omega
  have payload : words u = words m := by
    simp only [words,count,eq]
    apply List.map_congr_left
    intro i hit
    have lt : i < count m := List.mem_range.mp hit
    exact same _ (by unfold NativeElf.base guestWords; omega)
  refine ⟨HostFile.candidate_exact.mpr ⟨?_,?_,?_,?_⟩,congrArg (List.drop 5120) payload⟩
  · rw [formOK,same LENW (by decide)]; exact form
  · rw [elfOK,eq]; exact elf
  · rw [narrowOK,payload]; exact narrow
  · exact (congrArg Backend.Rv64.words32 payload).trans out

end FormLang.Stage2.ProofVector
