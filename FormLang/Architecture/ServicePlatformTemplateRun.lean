import FormLang.Architecture.ServicePlatformTemplate
import FormLang.Architecture.ServicePlatformBoot
import FormLang.Architecture.ServicePlatformBootReady
import FormLang.Architecture.ServicePlatformBootStable
import FormLang.Architecture.ServicePlatformBootCommit

/-! Execution from a candidate unpatched SERVICE template. Check the original
file before writing either slot, including bytes erased by staging. -/
namespace FormLang.Architecture.ServicePlatformTemplateRun
open Backend.X64ShippedImage Backend.X64ShippedAccept Hardware
open BootSerialReturn (S)
open ServicePlatformBootRun (World)
open ServicePlatformTemplate (prepare prepared)
open ServicePlatformSerialCount (hits)
def patch (w : World) : World := {w with file := prepare w.file}

def run (w : World) (limit : Nat) : Option (S × List ServiceDma.Reply) :=
  if w.file == shipped then ServicePlatformBootRun.run (patch w) limit else none

variable {w : World} {limit : Nat} {u : S} {rs : List ServiceDma.Reply}

theorem image (h : w.file = shipped) : (patch w).file = staged := by
  change prepare w.file = _
  rw [h,prepared]

theorem reject (i : Nat) (bad : w.file[i]? ≠ shipped[i]?) : run w limit = none := by
  have ne : w.file ≠ shipped := fun h => bad (congrArg (fun b : ByteArray => b[i]?) h)
  simp only [run,beq_iff_eq,ite_eq_right ne]

theorem accepted (w : World) (limit : Nat) : (run w limit).isSome ↔
    w.file = shipped ∧ ServiceModeSwitch.Ready w.mode ∧ w.s.length = 782 ∧ 119 ≤ hits w.lsr limit := by
  simp only [run,beq_iff_eq]
  split
  · rename_i h
    simp only [ServicePlatformBootRun.accepted,patch,h,prepared,true_and]
  · rename_i ne
    simp only [Option.isSome_none,Bool.false_eq_true,ne,false_and]

/-- The same file passed to the loader supplies the checked requests and
host oracle. An altered, truncated or extended wire cannot release the pair. -/
structure Certified (w : World) (limit : Nat) (u : S) (rs : List ServiceDma.Reply) : Prop where
  original : w.file = shipped
  input : BootInputWitness.Witness (patch w).file
  checker : ServiceCapstone.check (patch w).file = some (ServicePortLog.writes u.log)
  executed : ServicePlatformBootRun.run (patch w) limit = some (u,rs)
  complete : ServicePlatformBoot.Complete (patch w) limit u rs
  released : ServiceCertificate.released (patch w).file (2*u.x.r 0+1) (ServicePortLog.writes u.log) =
    some (some 42,some 255)
  exact : ∀ status uart a b, ServiceCertificate.released (patch w).file status uart = some (a,b) ↔
    status = 2*u.x.r 0+1 ∧ uart = ServicePortLog.writes u.log ∧ a = some 42 ∧ b = some 255

theorem sound (ok : run w limit = some (u,rs)) : Certified w limit u rs := by
  have file := ((accepted w limit).mp (Option.isSome_of_eq_some ok)).1
  rw [run,ite_eq_left (beq_iff_eq.mpr file)] at ok
  have c := ServicePlatformBoot.complete ok
  obtain ⟨_,_,_,_,_,st⟩ := c.stages
  refine ⟨file,?_,?_,ok,c,?_,?_⟩
  · apply BootInputWitness.validate_iff.mp
    change BootInputWitness.validate (prepare w.file) = true
    rw [file,ServicePlatformTemplate.validate]
  · rw [image file,st.safe.wire]
    exact Backend.X64StagedRun.admission
  · rw [image file,ServicePlatformRun.release]
    exact ⟨c.status,st.safe.wire,rfl,rfl⟩
  · intro status uart a b
    rw [image file,ServicePlatformRun.release,c.status,st.safe.wire]

/-- Start at the original file. No admission verdict, intermediate machine,
executed path, receipt or scheduling outcome is an input to this theorem. -/
theorem execute (w : World) (limit : Nat) :
    (∃ u rs, run w limit = some (u,rs) ∧ Certified w limit u rs) ↔
    w.file = shipped ∧ ServiceModeSwitch.Ready w.mode ∧ w.s.length = 782 ∧ 119 ≤ hits w.lsr limit := by
  rw [← accepted]
  constructor
  · rintro ⟨_,_,ok,_⟩
    exact Option.isSome_of_eq_some ok
  · intro h
    obtain ⟨⟨u,rs⟩,ok⟩ := Option.isSome_iff_exists.mp h
    exact ⟨u,rs,ok,sound ok⟩

/-- No hardware timing assertion. This is the shortest successful poll
prefix for an always-ready oracle, regardless of RAM contents and scratch. -/
theorem ready (initial scratch gf) :
    let env := ServicePlatformBootReady.world initial scratch gf (fun _ => 32)
    let w := {env with file := shipped}
    ∃ u rs, run w 119 = some (u,rs) ∧ Certified w 119 u rs ∧ u.reads = 119 ∧
      ∃ x n l i out, ServicePlatformBoot.Stages (patch w) 119 u rs x n l i out ∧
        ServicePlatformBoot.charged w.s.length n l i = 28886 := by
  intro env w
  have patched : patch w = env := by
    change {env with file := prepare shipped} = env
    rw [prepared]
    rfl
  have ok : (run w 119).isSome := by
    rw [run,ite_eq_left (by exact beq_iff_eq.mpr (show w.file = shipped from rfl)),patched]
    exact (ServicePlatformBootReady.ready initial scratch gf 119).mpr (Nat.le_refl _)
  obtain ⟨⟨u,rs⟩,ok⟩ := Option.isSome_iff_exists.mp ok
  have c := sound ok
  have eq := Nat.le_antisymm c.complete.fits c.complete.first.2.2
  obtain ⟨x,n,l,i,out,st⟩ := c.complete.stages
  refine ⟨u,rs,ok,c,eq,x,n,l,i,out,st,?_⟩
  have total := st.count
  rw [eq] at total
  exact total

#print axioms image
#print axioms reject
#print axioms accepted
#print axioms sound
#print axioms execute
#print axioms ready
end FormLang.Architecture.ServicePlatformTemplateRun
