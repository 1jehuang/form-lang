import FormLang.Stage2.HostPortAction
import FormLang.Stage2.HostedProofPort

/-!
# The external MADV_DONTNEED memory boundary

The launcher does not contain a zeroing loop for guest RAM. On an
anonymous, private guest mapping, a *successful* discard must make all
bytes in the requested virtual interval read as zero and frame the rest.
We assume this in the stable-translation RAM abstraction of `LinuxExec`,
not identity translation or stable physical Linux page frames. In
particular no host-word overlay is a premise of the syscall contract.
-/
namespace FormLang.Stage2.HostPort.Reset
open Hardware MemoryAccess LinuxSeed
open LinuxExec (State arena)
open SimdGuest.Host (lower)

/-- Physical image of the first `n` virtual bytes starting at the guest base. -/
def Target (w : Window) (n p : Nat) :=
  ∃ i, i < n ∧ check w.env .read (guestBase+i) = .ok p

structure Discard (w : Window) (n : Nat) (before after : Ram) : Prop where
  zero : ∀ p, Target w n p → after p = 0
  frame : ∀ p, ¬Target w n p → after p = before p

/-- A raw failure is allowed. Only the zero return of madvise commits the
anonymous mapping's discard and supplies the DF required by the caller. -/
def Watch (w : Window) (x reply : State) : Prop :=
  reply.reg .rax = 0 → reply.df = false ∧ Discard w (8*guestWords) x.mem reply.mem

variable {w : Window} {p : Nat} {m u : Ram} {ev : Event}

/-- A byte-by-byte realization of the external memory effect, not x86
instructions or an assertion that a kernel will grant the request. -/
theorem Discard.possible (w : Window) (n : Nat) (m : Ram) : ∃ u, Discard w n m u := by
  induction n with
  | zero => exact ⟨m,fun _ ⟨_,bad,_⟩ => (Nat.not_lt_zero _ bad).elim,fun _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨u,h⟩ := ih
    have last (p : Nat) : Target w (n+1) p ↔
        Target w n p ∨ check w.env .read (guestBase+n) = .ok p := by
      constructor
      · rintro ⟨i,hi,read⟩
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with sub | rfl
        · exact .inl ⟨i,sub,read⟩
        · exact .inr read
      · rintro (⟨i,hi,read⟩|read)
        · exact ⟨i,by omega,read⟩
        · exact ⟨n,by omega,read⟩
    cases eq : check w.env .read (guestBase+n) with
    | error err =>
      refine ⟨u,?_,?_⟩
      · intro p hp; apply h.zero; simpa only [last,eq,reduceCtorEq,or_false] using hp
      · exact fun p hp => h.frame p (fun mem => hp ((last p).mpr (.inl mem)))
    | ok q =>
      refine ⟨fun p => if p = q then 0 else u p,?_,?_⟩
      · intro p hp
        rw [last,eq,Except.ok.injEq] at hp
        split
        · rfl
        · rename_i miss; exact h.zero p (hp.resolve_right (Ne.symm miss))
      · intro p hp
        rw [last,eq,Except.ok.injEq,not_or] at hp
        rw [ite_eq_right (Ne.symm hp.2),h.frame _ hp.1]

/-- The last byte of guest word `guestWords-1` is inside, but no byte of
any lower-half word, caller home or return word belongs to the interval. -/
theorem target_iff : Target w (8*guestWords) p ↔ ∃ i, i < guestWords ∧ p ∈ w.ps (arena i) := by
  constructor
  · rintro ⟨b,hb,hit⟩
    have hi : b / 8 < guestWords := by omega
    obtain ⟨len,read⟩ := (resolve_ok_iff ..).mp (w.read _ (.inl (.ram hi)))
    have hj : b % 8 < (w.ps (arena (b/8))).length := by omega
    refine ⟨b/8,hi,List.mem_iff_getElem.mpr ⟨b%8,hj,?_⟩⟩
    have eq := read (b%8) hj
    rw [show arena (b/8) + b%8 = guestBase+b by unfold arena; omega,hit] at eq
    exact (Except.ok.inj eq).symm
  · rintro ⟨i,hi,hp⟩
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hp
    obtain ⟨len,read⟩ := (resolve_ok_iff ..).mp (w.read _ (.inl (.ram hi)))
    refine ⟨8*i+j,by omega,?_⟩
    rw [← Nat.add_assoc]; exact read _ hj

theorem Discard.off (h : Discard w (8*guestWords) m u) (outside : OffRAM w p) : u p = m p := by
  apply h.frame
  rw [target_iff]
  rintro ⟨i,hi,hp⟩
  apply outside (guestWords+i) (by unfold guestWords hostWords at *; omega)
  rwa [upper]

theorem Discard.lower (h : Discard w (8*guestWords) m u) {i : Nat} (hi : i < guestWords) :
    w.word u (lower i) = w.word m (lower i) := by
  apply word_eq
  intro p hp
  apply h.frame
  rw [target_iff]
  rintro ⟨j,hj,mem⟩
  exact w.separate _ _ hi (.inl (.ram hj)) p mem hp

private theorem decode_zero (ps : List Nat) (zero : ∀ p ∈ ps, u p = 0) :
    MemoryAccess.decode u ps = 0 := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [List.forall_mem_cons] at zero
    rw [MemoryAccess.decode,zero.1,ih zero.2]; rfl

theorem Discard.upper (h : Discard w (8*guestWords) m u) {i : Nat} (hi : i < guestWords) :
    w.word u (arena i) = 0 :=
  decode_zero _ (fun p hp => h.zero p (target_iff.mpr ⟨i,hi,hp⟩))

theorem Discard.mapped (h : Discard w (8*guestWords) m u) (cmd : HostedProof.Reset ev)
    (before : Mapped w m ev.before) : Mapped w u ev.after := by
  intro i hi
  rw [cmd.after,HostedProof.overlay]
  by_cases lo : i < guestWords
  · rw [ite_eq_right (by unfold guestWords at lo; omega),h.lower lo,before i hi]
  · have le := Nat.le_of_not_lt lo
    rw [ite_eq_left ⟨le,hi⟩]
    have idx : i - guestWords < guestWords := by unfold guestWords hostWords at *; omega
    have eq := h.upper idx
    rw [← HostPort.upper,Nat.add_sub_of_le le] at eq
    exact eq

end FormLang.Stage2.HostPort.Reset
