import FormLang.Architecture.ServicePlatformShimReturn
import FormLang.Architecture.ServicePlatformInvokeExitData

namespace FormLang.Architecture.ServicePlatformInvokePost
open Backend.X64 ServicePlatformUserTables BootByteWalk Sys.KBootPages

def put (m : Bytes) (d v : Nat) :=
  ServicePlatformFirstWrites.put (ServicePlatformInvokeExitData.tagged m) (Placement.dataPA .a + d) v

def post (m : Bytes) := put (put m 0 1) 8 42

open ServicePlatformInvokeExitData (leaf taggedAt)
open ServicePlatformShimReturn (answer)

def putAt (t : Tenant) (m : Bytes) (d v : Nat) :=
  ServicePlatformFirstWrites.put (taggedAt t m) (Placement.dataPA t + d) v

def postAt (t : Tenant) (m : Bytes) := putAt t (putAt t m 0 1) 8 (answer t)

private theorem before_data (t : Tenant) : leaf t < Placement.dataPA t := by
  cases t <;> decide

theorem words_at (t : Tenant) (m : Bytes) : word (postAt t m) (Placement.dataPA t) = 1 ∧
    word (postAt t m) (Placement.dataPA t + 8) = answer t := by
  constructor
  · refine Eq.trans (b := word (putAt t m 0 1) (Placement.dataPA t)) ?_ ?_
    · apply ServicePlatformYieldState.agree
      intro j lo hi
      have lt := before_data t
      unfold postAt
      rw [putAt, ServicePlatformFirstWrites.off _ _ _ _ (.inl hi),
        ServicePlatformInvokeExitData.off_at t _ j (by omega)]
    · rw [putAt, Nat.add_zero, ServicePlatformFirstWrites.readback]
  · unfold postAt
    rw [putAt, ServicePlatformFirstWrites.readback]
    cases t <;> rfl

theorem off_at (t : Tenant) (m : Bytes) (a : Nat) (ne : a ≠ leaf t)
    (sep : a < Placement.dataPA t ∨ Placement.dataPA t + 16 ≤ a) : postAt t m a = m a := by
  unfold postAt putAt
  rw [ServicePlatformFirstWrites.off _ _ _ _ (by omega),
    ServicePlatformInvokeExitData.off_at t _ a ne,
    ServicePlatformFirstWrites.off _ _ _ _ (by omega),
    ServicePlatformInvokeExitData.off_at t _ a ne]

theorem marked_at (t : Tenant) (m : Bytes) : postAt t m (leaf t) = taggedAt t m (leaf t) := by
  have lt := before_data t
  unfold postAt putAt
  rw [ServicePlatformFirstWrites.off _ _ _ _ (by omega)]
  refine Eq.trans ?_ (congrFun (ServicePlatformInvokeExitData.idem_at t m) (leaf t))
  simp only [taggedAt, dirty, mark, ite_true]
  rw [ServicePlatformFirstWrites.off _ _ _ _ (by omega)]
  simp only [mark, ite_true]

theorem kept_at (t : Tenant) (m : Bytes) (a : Nat) (al : a%8=0) (ne : a ≠ leaf t)
    (one : a ≠ Placement.dataPA t) (two : a ≠ Placement.dataPA t + 8) :
    word (postAt t m) a = word m a := by
  have la : leaf t % 8 = 0 := by cases t <;> decide
  have da : Placement.dataPA t % 8 = 0 := by cases t <;> decide
  apply ServicePlatformYieldState.agree
  intro j lo hi
  exact off_at t m j (by omega) (by omega)

theorem words (m : Bytes) : word (post m) (Placement.dataPA .a) = 1 ∧
    word (post m) (Placement.dataPA .a + 8) = 42 :=
  words_at .a m

theorem off (m : Bytes) (a : Nat) (ne : a ≠ 0x106008)
    (sep : a < 0x107000 ∨ 0x107010 ≤ a) : post m a = m a :=
  off_at .a m a ne sep

theorem marked (m : Bytes) : post m 0x106008 = ServicePlatformInvokeExitData.tagged m 0x106008 :=
  marked_at .a m

theorem kept (m : Bytes) (a : Nat) (al : a%8=0) (ne : a ≠ 0x106008)
    (one : a ≠ Placement.dataPA .a) (two : a ≠ Placement.dataPA .a + 8) :
    word (post m) a = word m a :=
  kept_at .a m a al ne one two

#print axioms words_at
#print axioms off_at
#print axioms marked_at
#print axioms kept_at
#print axioms words
#print axioms off
#print axioms marked
#print axioms kept

end FormLang.Architecture.ServicePlatformInvokePost
