import FormLang.Architecture.ServicePlatformInvokeExitData

namespace FormLang.Architecture.ServicePlatformInvokePost
open Backend.X64 ServicePlatformUserTables BootByteWalk Sys.KBootPages

def put (m : Bytes) (d v : Nat) :=
  ServicePlatformFirstWrites.put (ServicePlatformInvokeExitData.tagged m) (Placement.dataPA .a + d) v

def post (m : Bytes) := put (put m 0 1) 8 42

private theorem base : Placement.dataPA .a = 0x107000 := rfl

private theorem outside (m : Bytes) (a : Nat) (sep : a < 0x107000 ∨ 0x107010 ≤ a) :
    post m a = ServicePlatformInvokeExitData.tagged m a := by
  unfold post put
  rw [base, ServicePlatformFirstWrites.off _ _ _ _ (by omega)]
  by_cases h : a = 0x106008
  · subst a
    have eq : ServicePlatformFirstWrites.put (ServicePlatformInvokeExitData.tagged m)
        (0x107000 + 0) 1 0x106008 = ServicePlatformInvokeExitData.tagged m 0x106008 :=
      ServicePlatformFirstWrites.off _ _ _ _ (by decide)
    refine Eq.trans ?_ (congrFun (ServicePlatformInvokeExitData.idem m) 0x106008)
    exact congrArg (fun x : UInt8 => UInt8.ofNat (X86.setD x.toNat)) eq
  · rw [ServicePlatformInvokeExitData.off _ a h, ServicePlatformFirstWrites.off _ _ _ _ (by omega)]

theorem words (m : Bytes) : word (post m) (Placement.dataPA .a) = 1 ∧
    word (post m) (Placement.dataPA .a + 8) = 42 := by
  constructor
  · refine Eq.trans (b := word (put m 0 1) (Placement.dataPA .a)) ?_ ?_
    · apply ServicePlatformYieldState.agree
      intro j lo hi
      unfold post
      rw [put, ServicePlatformFirstWrites.off _ _ _ _ (.inl hi),
        ServicePlatformInvokeExitData.off _ j (by rw [base] at lo; omega)]
    · exact ServicePlatformFirstWrites.readback _ _ 1
  · exact ServicePlatformFirstWrites.readback _ _ 42

theorem off (m : Bytes) (a : Nat) (ne : a ≠ 0x106008)
    (sep : a < 0x107000 ∨ 0x107010 ≤ a) : post m a = m a :=
  (outside m a sep).trans (ServicePlatformInvokeExitData.off m a ne)

theorem marked (m : Bytes) : post m 0x106008 = ServicePlatformInvokeExitData.tagged m 0x106008 :=
  outside m _ (by decide)

theorem kept (m : Bytes) (a : Nat) (al : a%8=0) (ne : a ≠ 0x106008)
    (one : a ≠ Placement.dataPA .a) (two : a ≠ Placement.dataPA .a + 8) :
    word (post m) a = word m a := by
  rw [base] at one two
  apply ServicePlatformYieldState.agree
  intro j lo hi
  exact off m j (by omega) (by omega)

#print axioms words
#print axioms off
#print axioms marked
#print axioms kept

end FormLang.Architecture.ServicePlatformInvokePost
