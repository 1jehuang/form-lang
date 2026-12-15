import FormLang.Architecture.ServicePlatformFirstResume

/-! Ordered supervisor reads for the first return. Keep the code and the
consumed data framed separately from the two updated fields. -/
namespace FormLang.Architecture.ServicePlatformFirstWalk
open BootByteWalk ServicePlatformFirstCode ServicePlatformFirstData ServicePlatformFirstResume
open ServicePlatformStepMemory ServicePlatformStepRead ServiceSupervisor
open Sys.KBootPages (Tenant)
open Backend.X64ShippedAccept

structure Live (ram m : Bytes) : Prop where
  valid : ServicePlatformAccess.Valid m
  code : Text m
  kept : Kept m ram

variable {ram m initial : Bytes}

theorem start {x} (h : ServicePlatform.Handoff initial ram)
    (frame : ServicePlatformInitABI.Frame (ServicePlatformInitInput.input ram) x)
    (ok : Agrees m x) : Live ram m :=
  ⟨ok.valid, live h frame ok, kept h frame ok⟩

private theorem away {n : Bytes} (l : Live ram m) (v : ServicePlatformAccess.Valid n)
    (same : ∀ a, Outside a → (a < 0x1010c4 ∨ 0x101130 ≤ a) → n a = m a) : Live ram n := by
  refine ⟨v, l.code.transfer ?_, ?_⟩
  · intro a lo
    apply same a _ (by omega)
    intro t j _
    cases t <;> simp only [Sys.KBootPages.root] <;> omega
  · intro a key
    refine (same a ?_ (by omega)).trans (l.kept a key)
    intro t j hj
    cases t <;> simp only [Sys.KBootPages.root] <;> omega

theorem Live.write (l : Live ram m) (a v : Nat) (lo : 0x1010c4 ≤ a) (hi : a + 8 ≤ 0x101130) :
    Live ram (ServicePlatformFirstWrites.put m a v) := by
  refine away l (ServicePlatformFirstWrites.valid l.valid a v (by omega)) ?_
  intro j _ sep
  exact ServicePlatformFirstWrites.off m a v j (by omega)

theorem Live.pull (l : Live ram m) (t : Tenant) {pc n : Nat} {b : ByteArray}
    (pos : 0 < n) (lo : pc+n ≤ 0x103000)
    (text : ServiceLoader.block m pc n = b.data.toList) :
    ServicePlatformFirstResume.pull t pc n m b = some (b,postRam m t) ∧
      Live ram (postRam m t) := by
  cases n with
  | zero => contradiction
  | succ n =>
    obtain ⟨fetch,v,frame⟩ := windowExact l.valid t pc (n+1) (.inl lo)
    rw [ServicePlatformStepMarks.repeated] at fetch v frame
    refine ⟨?_, away l v (fun a o _ => frame a o)⟩
    simp [ServicePlatformFirstResume.pull,fetch,text,guard]

theorem Live.root (l : Live ram m) (h : ServicePlatform.Handoff initial ram) :
    word m 0x109008 = 0x103000 := by
  have eq := ServiceLoader.cold staged_receipt ram 0x109008 (by decide) (by decide)
  rw [ServicePlatform.reload h] at eq
  refine (l.kept.word 0x109008 (by decide)).trans (eq.trans ?_)
  have layout (b : ByteArray) : (BootImageEntry.cold b).mem 0x109008 =
      Sys.KBootPages.jobCR3 b .a := by rfl
  rw [layout]
  have image := Backend.X64ShippedPaired.staged_paired
  have pages := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp image).1).1
  simp only [Sys.KBootPages.accept,Bool.and_eq_true,List.all_eq_true,beq_iff_eq] at pages
  exact pages.2 .a (by simp)

#print axioms start
#print axioms Live.write
#print axioms Live.pull
#print axioms Live.root
end FormLang.Architecture.ServicePlatformFirstWalk
