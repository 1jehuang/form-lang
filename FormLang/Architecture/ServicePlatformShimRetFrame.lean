import FormLang.Architecture.ServicePlatformShimRet
import FormLang.Architecture.ServicePlatformShimFrame

namespace FormLang.Architecture.ServicePlatformShimRetFrame
open Backend.X64 Backend.X64ShippedAccept BootByteWalk
open ServicePlatformShimReturn (Published publish)
open ServiceLoaderTrace (QuotaKey)

open Sys.KBootPages (Tenant privateByte root)
open ServicePlatformInitBytes (byte readback)

theorem frame_at (t : Tenant) {x z n} (h : Published x z n t) (wr : Guest.Exit.Writable t x.m)
    (ptr : x.r 12 = Placement.dataVA t) :
    (∀ i j, j < 22 → (publish z).m.mem (BootInterrupt.frame i + 8*j) =
      x.m.mem (BootInterrupt.frame i + 8*j)) ∧
    (∀ a, QuotaKey a → (publish z).m.mem a = x.m.mem a) := by
  have keep (a : Nat) (away : ¬privateByte t a) : (publish z).m.mem a = x.m.mem a := by
    apply ServicePlatformShimRet.words_at t h wr ptr <;>
      simp [privateByte, Placement.dataPA, Guest.Low.Wrapper.Outside, Guest.Low.Wrapper.stackPA,
        Guest.Low.Wrapper.top, Guest.Low.Wrapper.pageVA] at away ⊢ <;> omega
  constructor
  · intro i j hj
    have bounds : (0x109000 ≤ BootInterrupt.frame i ∧ BootInterrupt.frame i + 176 ≤ 0x10d000) ∨
        0x113000 ≤ BootInterrupt.frame i := by cases i <;> decide
    apply keep
    cases t <;> simp only [privateByte, root] <;> omega
  · intro a key
    unfold QuotaKey at key
    apply keep
    cases t <;> simp only [privateByte, root] <;> omega

theorem held_at (t : Tenant) {x z n m} {i : Bool} (h : Published x z n t) (wr : Guest.Exit.Writable t x.m)
    (ptr : x.r 12 = Placement.dataVA t) (mem : x.m.mem = word m)
    (paid : Sys.KBootQuota.Held (ServicePlatformIntQuota.view m) i 1 false) :
    Sys.KBootQuota.Held (fun j => (publish z).m.mem (8*j)) i 1 false := by
  have keep (a : Nat) (key : QuotaKey a) : (publish z).m.mem a = word m a :=
    ((frame_at t h wr ptr).2 a key).trans (congrFun mem a)
  refine paid.move ⟨?_, ?_⟩
  · exact keep (8*Sys.KBootQuota.saved i) (by cases i <;> unfold QuotaKey <;> decide)
  · intro k hk
    apply keep
    right; right; right
    cases i <;> simp only [show Sys.KBootQuota.addr false = 0xc0040 from rfl,
      show Sys.KBootQuota.addr true = 0xc0047 from rfl] <;> omega

/-- B's projected publication preserves the earlier wipe of A's arena. -/
theorem clean {x z n m} (h : Published x z n .b) (mem : x.m.mem = word m)
    (wiped : ∀ j, privateByte .a j → m j = 0) :
    ∀ j, privateByte .a j → byte (publish z) j = 0 := by
  intro j hj
  refine (readback m (publish z) j ?_).trans (wiped j hj)
  have aligned : privateByte .a (j - j%8) := by
    simp [privateByte, root] at hj ⊢
    omega
  exact (h.peer _ aligned).trans (congrFun mem _)

theorem frame {x z n} (h : Published x z n) (wr : Guest.Exit.Writable .a x.m)
    (ptr : x.r 12 = Placement.dataVA .a) :
    (∀ i j, j < 22 → (publish z).m.mem (BootInterrupt.frame i + 8*j) =
      x.m.mem (BootInterrupt.frame i + 8*j)) ∧
    (∀ a, QuotaKey a → (publish z).m.mem a = x.m.mem a) :=
  frame_at .a h wr ptr

theorem held {x z n m} (h : Published x z n) (wr : Guest.Exit.Writable .a x.m)
    (ptr : x.r 12 = Placement.dataVA .a) (mem : x.m.mem = word m)
    (paid : ∀ i, Sys.KBootQuota.Held (ServicePlatformIntQuota.view m) i 1 false) :
    ∀ i, Sys.KBootQuota.Held (fun j => (publish z).m.mem (8*j)) i 1 false :=
  fun i => held_at .a h wr ptr mem (paid i)

#print axioms frame_at
#print axioms held_at
#print axioms clean
#print axioms frame
#print axioms held
end FormLang.Architecture.ServicePlatformShimRetFrame
