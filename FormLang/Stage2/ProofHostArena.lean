import FormLang.Stage2.ProofPortNative

/-! Non-vacuity of the mapped host entry. Use the scattered byte map,
including the real inner PUSH slot below the existing return address, and
any representable caller contents. This constructs a possible machine
state, not an OS allocator or the caller loop writing the arguments. -/
namespace FormLang.Stage2.ProofGate.Port
open HostPort (Window Entry Stack Mapped Bounded)
open Hardware.MemoryAccess
open LinuxExec.Staging (stack phys ps env)
open SimdGuest.Host.Witness (window)
open SimdGuest.Host (lower)
open LinuxSeed (hostWords hostBase)
open LinuxExec (State bank)
open ProofDriver (RAM)

private theorem pushed (k : Access) : resolve env k (stack-8) 8 = .ok (ps (stack-8)) := by
  apply (resolve_ok_iff ..).mpr
  refine ⟨List.length_range',?_⟩
  intro i hi
  unfold ps at hi ⊢
  rw [List.getElem_range']
  rw [List.length_range'] at hi
  have va : ¬stack-8+i ≥ 2^47 := by unfold stack; omega
  have pa : ¬phys (stack-8+i) ≥ 2^48 := by unfold phys stack; omega
  rw [← show phys (stack-8+i) = phys (stack-8) + 2*i by unfold phys; omega]
  cases k <;> simp [Hardware.MemoryAccess.check,env,va,pa] <;> rfl

private theorem apart {a : Nat} (off : a+8 ≤ stack-8 ∨ stack ≤ a) :
    ∀ p ∈ ps a, p ∉ ps (stack-8) := by
  intro p ha hb
  obtain ⟨_,_,left⟩ := List.mem_range'.mp ha
  obtain ⟨_,_,right⟩ := List.mem_range'.mp hb
  unfold stack phys at *
  omega

theorem stack_mapped : Stack window where
  room := by decide
  read := pushed .read
  write := pushed .write
  distinct := List.nodup_range' 2
  stack := apart (.inr (Nat.le_refl _))
  bank := fun r _ => apart (a := bank stack r) (.inr (by unfold bank; omega))
  ram := fun i hi => apart (a := lower i) (.inl (by
    unfold hostWords at hi
    unfold stack lower hostBase
    omega))

/-- Realize a complete initial arena. The event is only an index for the
generic memory representation lemma, not a service request or transition. -/
theorem Frame.replace {w : Window} {x : State} {dirty : RAM} (stack : Stack w) (entry : Entry w x)
    (fits : Bounded dirty) : ∃ y, Frame w y dirty := by
  let ev : HostPort.Event := ⟨0,(HostPort.view w x).mem,dirty⟩
  obtain ⟨y,h⟩ := (HostPort.Effect.exists_iff w x ev).mpr fits
  have ready : Entry w y := by
    refine ⟨?_,?_,?_,?_,h.df,h.outer.trans entry.ret⟩
    · rw [h.sp]; exact entry.sp
    · rw [h.keep .rbp (by simp [HostPort.Live])]; exact entry.bp
    · rw [h.keep .r15 (by simp [HostPort.Live])]; exact entry.base
    · rw [h.keep .r14 (by simp [HostPort.Live])]; exact entry.limit
  exact ⟨y,stack,ready,h.ram⟩

theorem representable {dirty : RAM} : (∃ y, Frame window y dirty) ↔ Bounded dirty := by
  constructor
  · rintro ⟨_,frame⟩; exact frame.mapped.bounded
  exact Frame.replace stack_mapped (SimdGuest.Host.Witness.entry (fun _ => 0))

end FormLang.Stage2.ProofGate.Port
