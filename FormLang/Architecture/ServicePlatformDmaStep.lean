import FormLang.Architecture.ServicePlatformStepWalk

/-! Confined DMA and one page-walked startup instruction. The no-bypass
condition is exactly the one in `Hardware.ServiceDma`: all device traffic
is represented by ordered, checked requests, with stable effective mappings
within each request and no racing accesses, unchecked or peer-to-peer DMA.
The physical bytes, not a reset copy, supply all fifteen instruction reads.
Data operands still use the projected XSt and `StepMemory.store` deltas.
This is not a device configuration, a cache model or a timing guarantee. -/
namespace FormLang.Architecture.ServicePlatformDma
open Backend.X64 BootByteWalk Hardware
open ServicePlatform (reserved)
open Sys.KBootPages (Tenant root)
open ServicePlatformInitBytes ServicePlatformInitPrefix
open ServicePlatformStep ServicePlatformStepMemory ServicePlatformStepMarks
open ServicePlatformStepRead
open ServiceSupervisor (postRam)

abbrev Batch := List (ServiceDma.Request reserved)

/-- Equality on the actual service reservation, including its holes. -/
def Same (m n : Bytes) : Prop := ∀ a, reserved a → m a = n a

local instance (a : Nat) : Decidable (reserved a) := by unfold reserved; infer_instance

/-- Decompose the byte map for the proof only. The runner never splices RAM. -/
def merge (m n : Bytes) : Bytes := fun a =>
  if reserved a then m a else n a

variable {m n : Bytes}

theorem inside (m n : Bytes) : Same (merge m n) m := fun _ h => ite_eq_left h

theorem outside (m n : Bytes) : ServiceDma.AgreeOutside reserved (merge m n) n :=
  fun _ h => ite_eq_right h

theorem Same.block (h : Same m n) {a k : Nat} (lo : 0x100000 ≤ a) (hi : a+k ≤ 0x800000) :
    ServiceLoader.block m a k = ServiceLoader.block n a k := by
  apply congrArg List.ofFn
  funext i
  exact h _ (by unfold reserved; omega)

theorem Same.valid (h : Same m n) (ok : ServicePlatformAccess.Valid n) :
    ServicePlatformAccess.Valid m := by
  have bytes (a k : Nat) (lo : 0x100000 ≤ a) (hi : a+k ≤ 0x800000) :
      readLE m a k = readLE n a k := by
    induction k generalizing a with
    | zero => rfl
    | succ k ih =>
      rw [readLE, readLE, h a ⟨lo,by omega⟩, ih (a+1) (by omega) (by omega)]
  intro t l hl
  have base : 0x103000 ≤ root t * 4096 ∧ root t * 4096 ≤ 0x110000 := by cases t <;> decide
  rw [word,bytes _ 8 (by omega) (by omega)]
  exact ok t l hl

/-- DMA can be evaluated on the exterior alone, including its read replies
and failures. Only the proof uses this normal form. -/
theorem traffic (rs : Batch) (m n : Bytes) : ServiceDma.run rs (merge m n) =
    (merge m (ServiceDma.run rs n).1, (ServiceDma.run rs n).2) := by
  obtain ⟨agree,replies⟩ := ServiceDma.run_agree rs (outside m n)
  refine Prod.ext ?_ replies
  funext a
  by_cases ha : reserved a
  · exact (ServiceDma.preserved (protectedByte := reserved) (before := merge m n)
      ⟨rs,rfl⟩ a ha).trans ((inside m n a ha).trans (inside m _ a ha).symm)
  · exact (agree a ha).trans (outside m _ a ha).symm

private theorem mark_merge (m n : Bytes) (a : Nat) (ha : reserved a) :
    access (merge m n) a = merge (access m a) n := by
  funext j
  by_cases eq : j = a
  · subst j
    rw [inside _ _ _ ha]
    simp only [access,mark,ite_true,inside m n a ha]
  · simp only [access,mark,ite_eq_right eq,merge]

theorem post_merge (m n : Bytes) (t : Tenant) :
    postRam (merge m n) t = merge (postRam m t) n := by
  let b := root t * 4096
  change access (access (access (merge m n) b) (b+4096)) (b+8192) = _
  rw [mark_merge _ _ _ (by cases t <;> unfold reserved b <;> decide),
    mark_merge _ _ _ (by cases t <;> unfold reserved b <;> decide),
    mark_merge _ _ _ (by cases t <;> unfold reserved b <;> decide)]
  rfl

/-- All projected stores during one instruction preserve the exterior. -/
def Framed (x y : XSt) : Prop := ∀ a, ¬ reserved a → y.m.mem a = x.m.mem a

/-- A direct path whose successive writes have been checked. -/
abbrev Local := Steps (fun pc x => ∀ {q y}, step pc x = some (q,y) → Framed x y)

variable {ram : Bytes} {x y : XSt} {pc q : Nat}

private theorem store_merge (fr : Framed x y) (m n : Bytes) :
    store x y (merge m n) = merge (store x y m) n := by
  funext a
  by_cases ha : reserved a
  · rw [inside _ _ _ ha]
    simp only [store, inside m n a ha]
  · have eq : byte x a = byte y a := by
      unfold reserved at ha
      rw [byte,byte,fr _ (by unfold reserved; omega)]
    rw [outside _ _ _ ha,store,ite_eq_left eq,outside _ _ _ ha]

private theorem window (a : Safe ram pc x) : 0x100000 ≤ pc ∧ pc + 15 ≤ 0x800000 := by
  have span := a.span
  obtain ⟨i,k,f,_⟩ := a.instruction
  by_cases lo : 0x10040d ≤ pc
  · omega
  simp [fetch,decodeWindow,lo,show ¬0x10050b ≤ pc by omega] at f

/-- The same PC, XSt and *all* reserved bytes as an uninterrupted step,
with exactly the supplied exterior. The fetch and decoder are not replaced
by a caller-supplied instruction. -/
theorem one {prior : List Tenant} (a : Safe ram pc x) (op : step pc x = some (q,y))
    (endp : Intact ram y) (fr : Framed x y) (ok : Agrees (marks prior (byte x)) x)
    (t : Tenant) (n : Bytes) :
    ServicePlatformStepWalk.advance t pc x (merge (marks prior (byte x)) n) =
      some (q,y,merge (marks (prior ++ [t]) (byte y)) n) ∧
    Agrees (marks (prior ++ [t]) (byte y)) y := by
  let m := marks prior (byte x)
  obtain ⟨lo,hi⟩ := window a
  have read := (windowExact ((inside m n).valid ok.valid) t pc 15 a.span).1
  have valid := (ServicePlatformStepWalk.one a op endp ok t).2
  rw [overlay a.intact.frame endp.frame prior t] at valid
  refine ⟨?_,valid⟩
  have block : ServiceLoader.block m pc 15 = ServiceLoader.block (byte x) pc 15 := by
    apply congrArg List.ofFn
    funext j
    apply ok.outside
    intro u l hl
    have span := a.span
    cases u <;> simp only [root] <;> omega
  rw [(inside m n).block lo hi,block] at read
  dsimp only [m] at read
  unfold step fetch at op
  simp only [ServicePlatformStepWalk.advance,read,Option.bind_eq_bind,Option.bind_some,op,pure]
  rw [← overlay a.intact.frame endp.frame prior t,repeated t _ 14,repeated t _ 14,
    post_merge,store_merge fr]

#print axioms traffic
#print axioms one
end FormLang.Architecture.ServicePlatformDma
