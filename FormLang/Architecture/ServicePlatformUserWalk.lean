import FormLang.Architecture.ServicePlatformStepLaunch
import FormLang.Architecture.ServicePlatformUserSeed
import FormLang.Architecture.ServicePlatformUserStore

/-! Execute the same startup interpreter on byte-indexed physical tables.
The projected gate writer and the landing CALL update incoming bytes before
the first instruction. The word machine uses its warmed table indices for data
operands. The representation relation below describes the output, not a
repair pass on the final memory. -/
namespace FormLang.Architecture.ServicePlatformUserWalk
open Backend.X64 BootByteWalk Sys.KBootPages ServicePlatformStep
open ServicePlatformStepMemory ServicePlatformStepRead ServicePlatformStepWalk
open ServicePlatformUserSeed ServicePlatformUserTables ServicePlatformInitPrefix
open ServicePlatformStepLaunch ServicePlatformInitInput ServicePlatformInitBytes
open ServicePlatformStepMarks ServiceSupervisor

variable {initial ram m : Bytes} {x y z : XSt} {pc q k : Nat}

private theorem access_eq (ram m : Bytes) (a : Nat) (align : a % 4096 = 0)
    (lo : 0x103000 ≤ a) :
    access (backing ram m) a = backing ram (access m a) := by
  funext j
  by_cases eq : j = a
  · subst j
    rw [unchanged ram (access m a) _ (by omega) (by omega) (by omega)]
    simp only [access,mark,unchanged ram m a (by omega) (by omega) (by omega)]
  · rw [show access (backing ram m) a j = backing ram m j from ite_eq_right eq]
    exact local_eq ram _ _ j (ite_eq_right eq).symm

private theorem low_eq (ram m : Bytes) (t : Tenant) :
    afterReads t (backing ram m) 15 = backing ram (afterReads t m 15) := by
  rw [repeated t _ 14, repeated t m 14, postRam, postRam]
  iterate 3 rw [access_eq _ _ _ (by cases t <;> decide) (by cases t <;> decide)]

private theorem same_code (ram m : Bytes) (span : pc + 15 ≤ 0x101000 ∨ 0x117000 ≤ pc ∧ pc + 15 ≤ 2^21) :
    ServiceLoader.block (backing ram m) pc 15 = ServiceLoader.block m pc 15 := by
  apply congrArg List.ofFn
  funext j
  exact unchanged ram m _ (by omega) (by omega) (by omega)

private theorem advance_eq (a : Safe ram pc x) (op : step pc x = some (q,y))
    (next : Intact ram y) (ok : Agrees m x) (tab : Tables (backing ram m)) (t : Tenant) :
    advance t pc x (backing ram m) = some (q,y,backing ram (store x y (afterReads t m 15))) ∧
      Tables (backing ram (store x y (afterReads t m 15))) := by
  have post := ServicePlatformUserStore.step a.intact.frame next.frame tab t
  rw [low_eq,store_eq a.intact.frame next.frame] at post
  refine ⟨?_,post⟩
  have bytes : ServiceLoader.block m pc 15 = ServiceLoader.block (byte x) pc 15 := by
    apply congrArg List.ofFn
    funext j
    apply ok.outside
    intro t l hl
    have span := a.span
    cases t <;> simp only [root] <;> omega
  have actual := (windowExact tab.valid t pc 15 a.span).1
  rw [same_code ram m a.codeSpan,bytes,low_eq] at actual
  unfold step fetch at op
  simp only [ServicePlatformStepWalk.advance,actual,Option.bind_eq_bind,Option.bind_some,op,
    pure,store_eq a.intact.frame next.frame]

/-- Agreement on failures as well as successful prefixes. The result on
physical bytes has the original page tables, up to the walks' A/D bits. -/
def Projects (ram : Bytes) (projected actual : Option (Nat × XSt × Bytes)) : Prop :=
  match projected with
  | none => actual = none
  | some (p,y,n) => actual = some (p,y,backing ram n) ∧ Tables (backing ram n)

private theorem lift (path : Path ram pc x 0x10011b z k) (endp : Intact ram z)
    (ts : List Tenant) (ok : Agrees m x) (tab : Tables (backing ram m)) :
    Projects ram (ServicePlatformStepWalk.run ts pc x m)
      (ServicePlatformStepWalk.run ts pc x (backing ram m)) := by
  induction ts generalizing k pc x m with
  | nil => exact ⟨rfl,tab⟩
  | cons t ts ih =>
    cases path with
    | refl => simp [ServicePlatformStepWalk.run,ServicePlatformStepWalk.stop,Projects]
    | @cons p y r w _ _ n safe op tail =>
      have next : Intact ram w := by
        cases tail with
        | refl => exact endp
        | cons a _ _ => exact a.intact
      have model := one safe op next ok t
      have raw := advance_eq safe op next ok tab t
      simp only [ServicePlatformStepWalk.run,model.1,raw.1,Option.bind_eq_bind,Option.bind_some]
      exact ih tail model.2 raw.2

/-- Start with handoff RAM, projected IDT writes and the CALL return word.
There is no table reconstruction during or after the run. -/
def physical (ram : Bytes) (ts : List Tenant) :=
  ServicePlatformStepWalk.run ts 0x10040d (input ram) (seed ram)

theorem project (h : ServicePlatform.Handoff initial ram) (c : Connected ram z k)
    (ts : List Tenant) : Projects ram (walked ram ts) (physical ram ts) := by
  have tab : Tables (seed ram) := by
    intro t l hl i hi
    have roots : root t = 259 ∨ root t = 269 := by cases t <;> decide
    have same (a n : Nat) (lo : 0x103000 ≤ a) (sep : a+n ≤ 0x107000 ∨ 0x10d000 ≤ a) :
        readLE (seed ram) a n = readLE ram a n := by
      induction n generalizing a with
      | zero => rfl
      | succ n ih => rw [readLE, readLE.eq_2 ram a n,seed_off _ a (by omega) (by omega) (by omega),
          ih _ (by omega) (by omega)]
    rw [word,same _ _ (by omega) (by omega)]
    exact ServicePlatformUserTables.loaded h t l hl i hi
  unfold physical
  rw [seed_eq h] at tab ⊢
  exact lift c.path c.returned ts c.seed tab

theorem prefix_run (h : ServicePlatform.Handoff initial ram) (c : Connected ram z k)
    (ts : List Tenant) (p : ServicePlatformStep.Trace 0x10040d (input ram) pc y ts.length) :
    physical ram ts = some (pc,y,backing ram (marks ts (byte y))) ∧
      Tables (backing ram (marks ts (byte y))) := by
  have r := project h c ts
  rw [(c.walk ts p).1] at r
  exact r

#print axioms project
#print axioms prefix_run
end FormLang.Architecture.ServicePlatformUserWalk
