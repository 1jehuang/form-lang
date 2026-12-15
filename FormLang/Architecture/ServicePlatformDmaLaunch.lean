import FormLang.Architecture.ServicePlatformInstallBoot
import FormLang.Architecture.ServicePlatformDmaFrame
import FormLang.Architecture.ServicePlatformDmaRun
import FormLang.Architecture.ServicePlatformUserWalk
import FormLang.Architecture.ServicePlatformRun

/-! DMA on the physical paired startup. The same checked handoff and
`Started` supply both guests and the one returned XSt. The byte runner starts
at the long-mode landing and consumes the installed tables and CALL store. The warmed word machine
still supplies all data operands. No instruction fetch or DMA batch is
synthesized from the logical account state. -/
namespace FormLang.Architecture.ServicePlatformDma
open Backend.X64 Backend.X64ShippedAccept BootByteWalk Hardware
open ServicePlatformInitBytes ServicePlatformInitInput ServicePlatformStepMarks
open ServicePlatformUserSeed ServicePlatformUserWalk ServicePlatformUserTables
open ServicePlatformStepLaunch (walked)
open ServicePlatformRun (Started)
open ServicePlatform (reserved)

/-- First run the uninterrupted landing and setup. Device interleaving starts
at the native CALL target, one batch per instruction and a final batch at the cut. -/
def startup (ram : Bytes) (s : Schedule) (last : Batch) (ip : Nat := 0x100049) : Option Result := do
  let a ← ServicePlatformInstallBoot.setup ram ip
  run last s a.pc a.cpu a.ram

theorem prepared {initial ram} (h : ServicePlatform.Handoff initial ram) (s : Schedule) (last : Batch) :
    startup ram s last = run last s 0x10040d (input ram) (seed ram) := by
  rw [startup, ServicePlatformInstallBoot.ready h]
  rfl

#print axioms prepared

/-- Expected RAM at a cut, not used by `startup`. -/
def memory (ram : Bytes) (s : Schedule) (last : Batch) (y : XSt) :=
  merge (backing ram (marks (roots s) (byte y))) (ServiceDma.run (requests last s) ram).1

variable {initial ram m n : Bytes} {x y : XSt} {B k pc : Nat} {lsr : Nat → Nat}
  {mode : ServiceModeSwitch.Input} {scratch : Sys.X86Trap.St} {gf : Nat → Nat}
  {retire : BootInterrupt.Hook} {p : ServiceRun.Pair staged B lsr}
  {s : Schedule} {last : Batch} {rs : List ServiceDma.Reply}

theorem Same.tables (eq : Same m n) (tab : Tables n) : Tables m := by
  intro t l hl i hi
  have range : Sys.KBootPages.root t = 259 ∨ Sys.KBootPages.root t = 269 := by cases t <;> decide
  rw [word,eq.bytes _ 8 (by omega) (by omega)]
  exact tab t l hl i hi

private theorem seed_merge (ram : Bytes) : merge (seed ram) ram = seed ram := by
  funext a
  by_cases ha : reserved a
  · exact inside _ _ a ha
  · unfold reserved at ha
    exact (outside _ _ a ha).trans (seed_off ram a (by omega) (by omega) (by omega)).symm

@[simp] theorem roots_length (s : Schedule) : (roots s).length = s.length := List.length_map _

/-- Removing the DMA batches gives exactly the existing physical runner,
including failure on an excessive root list. The exterior and all replies
are those of the concatenated requests alone. -/
theorem factor (h : ServicePlatform.Handoff initial ram)
    (started : Started ram mode scratch gf retire p x k) (s : Schedule) (last : Batch) :
    startup ram s last = (physical ram (roots s)).map
      (combine (ServiceDma.run (requests last s) ram)) := by
  have c := (started.connected h).1
  have baseline : Realizes 0x10040d (input ram) (seed ram) := by
    intro ts pc y path
    obtain ⟨actual,tables⟩ := prefix_run h c ts path
    exact ⟨_,actual,tables.valid⟩
  have r := follow c.path (frame h (started.launch ram gf)) baseline s last ram
  rw [seed_merge] at r
  rw [prepared h]
  exact r

/-- No holes in the attainable prefix lengths. Overrunning the RET fails. -/
theorem length_iff (h : ServicePlatform.Handoff initial ram)
    (started : Started ram mode scratch gf retire p x k) (s : Schedule) (last : Batch) :
    (startup ram s last).isSome ↔ s.length ≤ k+49 := by
  have c := (started.connected h).1
  rw [factor h started,Option.isSome_map,← roots_length s,← c.length_iff]
  have eq := project h c (roots s)
  cases e : walked ram (roots s) with
  | none => rw [e] at eq; rw [show physical _ _ = none from eq]
  | some v =>
    obtain ⟨pc,y,b⟩ := v
    rw [e] at eq
    rw [eq.1]; rfl

/-- Both directions for every cut, including zero instructions. The PC,
register and word machine agree with the direct trace, the byte memory is
fully characterized, and fault replies are retained. -/
theorem prefix_iff (h : ServicePlatform.Handoff initial ram)
    (started : Started ram mode scratch gf retire p x k) :
    startup ram s last = some (pc,y,m,rs) ↔
      ServicePlatformStep.Trace 0x10040d (input ram) pc y s.length ∧
      m = memory ram s last y ∧ rs = (ServiceDma.run (requests last s) ram).2 := by
  have c := (started.connected h).1
  rw [factor h started]
  constructor
  · intro found
    have eq := project h c (roots s)
    cases e : walked ram (roots s) with
    | none => rw [e] at eq; rw [show physical _ _ = none from eq] at found; contradiction
    | some v =>
      obtain ⟨u,z,b⟩ := v
      rw [e] at eq
      rw [eq.1] at found
      obtain ⟨path,rfl⟩ := (c.walk_iff _ _).mp e
      rw [roots_length] at path
      simp only [Option.map_some,combine,Option.some.injEq,Prod.mk.injEq] at found
      obtain ⟨rfl,rfl,rfl,rfl⟩ := found
      exact ⟨path,rfl,rfl⟩
  · rintro ⟨path,rfl,rfl⟩
    rw [← roots_length s] at path
    rw [(prefix_run h c _ path).1]; rfl

/-- The protected observation includes both complete physical table blocks,
all previous fetch marks and every reserved data byte of the no-DMA execution. -/
theorem protected_prefix (h : ServicePlatform.Handoff initial ram)
    (started : Started ram mode scratch gf retire p x k)
    (found : startup ram s last = some (pc,y,m,rs)) :
    s.length ≤ k+49 ∧ (s.length < k+49 → ServicePlatformStep.Safe ram pc y) ∧
    Tables m ∧ (∃ b, physical ram (roots s) = some (pc,y,b) ∧ Same m b) ∧
    ServiceDma.AgreeOutside reserved m (ServiceDma.run (requests last s) ram).1 ∧
    rs = (ServiceDma.run (requests last s) ram).2 := by
  obtain ⟨path,rfl,rfl⟩ := (prefix_iff h started).mp found
  have c := (started.connected h).1
  obtain ⟨le,_,_,_,safe,_⟩ := c.cut path
  rw [← roots_length s] at path
  obtain ⟨actual,tab⟩ := prefix_run h c _ path
  exact ⟨le,safe,(inside _ _).tables tab,⟨_,actual,inside _ _⟩,outside _ _,rfl⟩

/-- Include pre-handoff traffic. For fixed requests and payloads the whole
reply trace can be computed without the ELF, the guest pair, or *any*
protected input bytes. No assertion about timing or request selection. -/
theorem replies {pre : Batch} {old : List ServiceDma.Reply}
    (handoff : ServiceDma.run pre (ServiceLoader.load staged initial) = (ram,old))
    (started : Started ram mode scratch gf retire p x k)
    (found : startup ram s last = some (pc,y,m,rs))
    (eq : ServiceDma.AgreeOutside reserved initial n) :
    let d := ServiceDma.run (pre ++ requests last s) n
    ServiceDma.AgreeOutside reserved m d.1 ∧ old ++ rs = d.2 := by
  have h : ServicePlatform.Handoff initial ram := ⟨pre,congrArg Prod.fst handoff⟩
  obtain ⟨_,_,_,_,keep,reply⟩ := protected_prefix h started found
  have outsideLoad : ServiceDma.AgreeOutside reserved (ServiceLoader.load staged initial) n := by
    intro a ha
    rw [← eq a ha,ServiceLoader.byte staged_receipt]
    unfold reserved at ha
    rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega)]
  obtain ⟨same,answer⟩ := ServiceDma.run_agree (pre ++ requests last s) outsideLoad
  rw [run_append pre _ (ServiceLoader.load staged initial),handoff] at same answer
  exact ⟨fun a ha => (keep a ha).trans (same a ha),by rw [reply]; exact answer⟩

/-- Accept only the actual first-job PC, after the final batch. -/
def returned (ram : Bytes) (s : Schedule) (last : Batch) (ip : Nat := 0x100049) : Option (XSt × Bytes × List ServiceDma.Reply) := do
  let (pc,y,m,rs) ← startup ram s last ip
  guard (pc == 0x10011b)
  return (y,m,rs)

theorem exact_return (h : ServicePlatform.Handoff initial ram)
    (started : Started ram mode scratch gf retire p x k) (s : Schedule) (last : Batch) :
    returned ram s last = if s.length = k+49 then
      some (x,memory ram s last x,(ServiceDma.run (requests last s) ram).2) else none := by
  have c := (started.connected h).1
  unfold returned
  split
  next len =>
    have done : startup ram s last = some (0x10011b,x,memory ram s last x,
        (ServiceDma.run (requests last s) ram).2) :=
      (prefix_iff h started).mpr ⟨by rw [len]; exact ServicePlatformStepCuts.trace c.path,rfl,rfl⟩
    rw [done]; rfl
  next len =>
    cases found : startup ram s last with
    | none => rfl
    | some v =>
      obtain ⟨pc,y,b,out⟩ := v
      obtain ⟨le,_,tail,_⟩ := c.cut ((prefix_iff h started).mp found).1
      have ne : pc ≠ 0x10011b := by
        intro e
        subst pc
        generalize count : k+49 - s.length = j at tail
        cases tail with
        | refl => omega
        | cons _ op _ => rw [ServicePlatformStepCuts.stop] at op; contradiction
      simp [ne,guard]

#print axioms factor
#print axioms length_iff
#print axioms prefix_iff
#print axioms protected_prefix
#print axioms replies
#print axioms exact_return
end FormLang.Architecture.ServicePlatformDma
