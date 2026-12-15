import FormLang.Architecture.ServicePlatformStepCuts
import FormLang.Architecture.ServicePlatformStepMarks

/-! Ordered instruction walks for the startup projection. One root choice
per instruction, fifteen consecutive byte walks, then one projected data
update. The auxiliary byte memory is neither reinitialized between steps
nor substituted for the word machine on data operands. No fetch cache,
asynchronous event, physical CR3 switch or hardware cycle claim. -/
namespace FormLang.Architecture.ServicePlatformStepWalk
open Backend.X64 BootByteWalk Sys.KBootPages ServicePlatformInitPrefix
open ServicePlatformInitBytes ServicePlatformStep ServicePlatformStepMemory
open ServicePlatformStepRead ServicePlatformStepMarks

def advance (t : Tenant) (pc : Nat) (x : XSt) (m : Bytes) : Option (Nat × XSt × Bytes) := do
  let (bs, next) ← gather t pc m 15
  let (q, y) ← applyDecoded pc x (decodeWindow pc bs)
  return (q, y, store x y next)

/-- No implicit stopping or padding of the root list. Each root pays for one
instruction, and attempting to run beyond the outer RET fails. -/
def run (ts : List Tenant) (pc : Nat) (x : XSt) (m : Bytes) : Option (Nat × XSt × Bytes) :=
  match ts with
  | [] => some (pc,x,m)
  | t :: tail => do
    let (q,y,next) ← advance t pc x m
    run tail q y next

variable {ram m : Bytes} {pc q n : Nat} {x y : XSt}

private theorem block (a : Safe ram pc x) (ok : Agrees m x) :
    ServiceLoader.block m pc 15 = ServiceLoader.block (byte x) pc 15 := by
  unfold ServiceLoader.block
  apply congrArg (@List.ofFn UInt8 15)
  funext j
  apply ok.outside
  intro t l hl
  have span := a.span
  cases t <;> simp only [root] <;> omega

/-- The decoder and its operand bytes come from the ordered walks. No
independent instruction or destination is supplied by the caller. -/
theorem one (a : Safe ram pc x) (op : step pc x = some (q,y))
    (endp : Intact ram y) (ok : Agrees m x) (t : Tenant) :
    advance t pc x m = some (q,y,store x y (afterReads t m 15)) ∧
    Agrees (store x y (afterReads t m 15)) y := by
  obtain ⟨reads,valid,unchanged⟩ := windowExact ok.valid t pc 15 a.span
  rw [block a ok] at reads
  refine ⟨?_,ServicePlatformStepStore.transfer a.intact.frame endp.frame
    ⟨valid,fun v h => (unchanged v h).trans (ok.outside v h)⟩⟩
  unfold step fetch at op
  simp only [advance, reads, Option.bind_eq_bind, Option.bind_some, op, pure]

theorem stop (t : Tenant) (x : XSt) (m : Bytes) : advance t 0x10011b x m = none := by
  unfold advance
  cases gather t 0x10011b m 15 <;> simp [decodeWindow, applyDecoded]

private theorem start (p : Path ram pc x q y n) (endp : Intact ram y) : Intact ram x := by
  cases p with
  | refl => exact endp
  | cons a _ _ => exact a.intact

/-- Run an entire certified prefix, starting with the actual accumulated marks.
Neither leaf hits nor extra hypotheses about the data deltas are required. -/
theorem follow (p : Path ram pc x q y n) (endp : Intact ram y)
    (ts prior : List Tenant) (count : ts.length = n) (ok : Agrees (marks prior (byte x)) x) :
    run ts pc x (marks prior (byte x)) = some (q,y,marks (prior ++ ts) (byte y)) ∧
      Agrees (marks (prior ++ ts) (byte y)) y := by
  induction p generalizing ts prior with
  | refl =>
    obtain rfl := List.eq_nil_of_length_eq_zero count
    rw [List.append_nil]
    exact ⟨rfl,ok⟩
  | @cons pc x u z q y k safe op tail ih =>
    cases ts with
    | nil => contradiction
    | cons t ts =>
      have next := start tail endp
      have a := one safe op next ok t
      rw [overlay safe.intact.frame next.frame prior t] at a
      have done := ih endp ts (prior ++ [t]) (Nat.succ.inj count) a.2
      rw [List.append_assoc, List.singleton_append] at done
      simp only [run, a.1, Option.bind_eq_bind, Option.bind_some]
      exact done

/-- Excess fuel is not silently discarded. -/
theorem excess {k z} (full : Path ram pc x 0x10011b z k) (endp : Intact ram z)
    (ts : List Tenant) (large : k < ts.length) (ok : Agrees m x) : run ts pc x m = none := by
  induction ts generalizing pc x k m with
  | nil => simp at large
  | cons t ts ih =>
    cases full with
    | refl => simp [run, stop]
    | cons a op tail =>
      have res := one a op (start tail endp) ok t
      simp only [run, res.1, Option.bind_eq_bind, Option.bind_some]
      exact ih tail (Nat.lt_of_succ_lt_succ large) res.2

#print axioms one
#print axioms follow
#print axioms excess
end FormLang.Architecture.ServicePlatformStepWalk
