import FormLang.Architecture.ServicePlatformStepRead
import FormLang.Architecture.ServicePlatformStepStore

namespace FormLang.Architecture.ServicePlatformStepMarks
open Backend.X64 BootByteWalk Sys.KBootPages ServiceSupervisor ServicePlatformStepRead
open ServicePlatformStepMemory ServicePlatformInitInput ServicePlatformInitABI ServicePlatformInitBytes

/-- One low-chain mark for each instruction fetch, in execution order. -/
def marks (ts : List Tenant) (m : Bytes) : Bytes := ts.foldl postRam m

@[simp] theorem marks_nil (m : Bytes) : marks [] m = m := rfl

theorem marks_snoc (ts : List Tenant) (t : Tenant) (m : Bytes) :
    marks (ts ++ [t]) m = postRam (marks ts m) t := by
  simp [marks, List.foldl_append]

private def accessed (v : UInt8) := UInt8.ofNat (X86.setA v.toNat)

private theorem twice (v : UInt8) : accessed (accessed v) = accessed v := by
  decide +revert

private theorem atByte (m : Bytes) (p a : Nat) :
    access m p a = if a = p then accessed (m a) else m a := by
  by_cases h : a = p <;> simp [access, mark, accessed, h]

private theorem postAt (m : Bytes) (t : Tenant) (a : Nat) :
    postRam m t a = if a = root t * 4096 ∨ a = root t * 4096 + 4096 ∨
      a = root t * 4096 + 8192 then accessed (m a) else m a := by
  let b := root t * 4096
  change access (access (access m b) (b+4096)) (b+8192) a =
    if a = b ∨ a = b+4096 ∨ a = b+8192 then accessed (m a) else m a
  by_cases h₀ : a = b
  · subst a; simp [atByte]
  by_cases h₁ : a = b+4096
  · subst a; simp [atByte]
  simp [atByte, h₀, h₁]

private theorem idem (m : Bytes) (t : Tenant) : postRam (postRam m t) t = postRam m t := by
  funext a
  simp only [postAt]
  split <;> simp [twice]

theorem repeated (t : Tenant) (m : Bytes) (n : Nat) :
    afterReads t m (n+1) = postRam m t := by
  induction n generalizing m with
  | zero => rfl
  | succ n ih => rw [afterReads, ih, idem]

variable {ram : Bytes} {x y : XSt}

private theorem commute (f : Frame (input ram) x) (g : Frame (input ram) y)
    (m : Bytes) (t : Tenant) : store x y (postRam m t) = postRam (store x y m) t := by
  funext a
  rw [postAt (store x y m)]
  split
  · next h =>
      have keep (r : Bytes) : store x y r a = r a := by
        rcases h with rfl | rfl | rfl
        · simpa using ServicePlatformStepStore.kept f g r t 0 (by decide) 0 (by decide)
        · exact ServicePlatformStepStore.kept f g r t 1 (by decide) 0 (by decide)
        · exact ServicePlatformStepStore.kept f g r t 2 (by decide) 0 (by decide)
      rw [keep, keep, postAt, ite_eq_left h]
  · next h => simp only [store, postAt, ite_eq_right h]

private theorem commuteMarks (f : Frame (input ram) x) (g : Frame (input ram) y)
    (ts : List Tenant) (m : Bytes) : store x y (marks ts m) = marks ts (store x y m) := by
  induction ts generalizing m with
  | nil => rfl
  | cons t ts ih =>
    change store x y (marks ts (postRam m t)) = marks ts (postRam (store x y m) t)
    rw [ih, commute f g]

theorem overlay (f : Frame (input ram) x) (g : Frame (input ram) y) (ts : List Tenant)
    (t : Tenant) : store x y (afterReads t (marks ts (byte x)) 15) =
      marks (ts ++ [t]) (byte y) := by
  have base : store x y (byte x) = byte y := by
    funext a
    simp [store]
  rw [repeated t _ 14, ← marks_snoc, commuteMarks f g, base]

end FormLang.Architecture.ServicePlatformStepMarks
