import FormLang.Architecture.ServicePlatformShimRet
import FormLang.Architecture.ServicePlatformShimFrame

namespace FormLang.Architecture.ServicePlatformShimRetFrame
open Backend.X64 Backend.X64ShippedAccept BootByteWalk
open ServicePlatformShimReturn (Published publish)
open ServiceLoaderTrace (QuotaKey)

theorem frame {x z n} (h : Published x z n) (wr : Guest.Exit.Writable .a x.m)
    (ptr : x.r 12 = Placement.dataVA .a) :
    (∀ i j, j < 22 → (publish z).m.mem (BootInterrupt.frame i + 8*j) =
      x.m.mem (BootInterrupt.frame i + 8*j)) ∧
    (∀ a, QuotaKey a → (publish z).m.mem a = x.m.mem a) := by
  have keep (a : Nat) (away : a < 0x107000 ∨ 0x109000 ≤ a) :
      (publish z).m.mem a = x.m.mem a := by
    apply ServicePlatformShimRet.words h wr ptr
    · change a < 0x108fc8 ∨ 0x108ff8 ≤ a
      omega
    · change a ≠ 0x107000
      omega
    · change a ≠ 0x107008
      omega
  constructor
  · intro i j _
    have lo : 0x109000 ≤ BootInterrupt.frame i := by cases i <;> decide
    exact keep _ (.inr (Nat.le_trans lo (Nat.le_add_right _ _)))
  · intro a key
    unfold QuotaKey at key
    exact keep a (by omega)

theorem held {x z n m} (h : Published x z n) (wr : Guest.Exit.Writable .a x.m)
    (ptr : x.r 12 = Placement.dataVA .a) (mem : x.m.mem = word m)
    (paid : ∀ i, Sys.KBootQuota.Held (ServicePlatformIntQuota.view m) i 1 false) :
    ∀ i, Sys.KBootQuota.Held (fun j => (publish z).m.mem (8*j)) i 1 false := by
  have keep (a : Nat) (key : QuotaKey a) : (publish z).m.mem a = word m a :=
    ((frame h wr ptr).2 a key).trans (congrFun mem a)
  intro i
  refine (paid i).move ⟨?_, ?_⟩
  · exact keep (8*Sys.KBootQuota.saved i) (by cases i <;> unfold QuotaKey <;> decide)
  · intro k hk
    apply keep
    right; right; right
    cases i <;> simp only [show Sys.KBootQuota.addr false = 0xc0040 from rfl,
      show Sys.KBootQuota.addr true = 0xc0047 from rfl] <;> omega

#print axioms frame
#print axioms held
end FormLang.Architecture.ServicePlatformShimRetFrame
