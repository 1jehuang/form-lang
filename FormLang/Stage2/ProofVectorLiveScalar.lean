import FormLang.Stage2.ProofVectorLiveMachine
import FormLang.Stage2.ProofVectorLiveWord

/-!
# Scalar LD and SD on the live mixed machine

The effective address can be any register value, not just the result of a
source-safe expansion. Invert the mixed address and backing checks before
relating them to translation through the current resident bytes. As in the
live machine, absence of a normal step does not specify trap behavior.
-/
namespace FormLang.Stage2.ProofVector.Live
open Backend.Rv64 NativePhysical NativeTrapRun
open Simd (Word)
open Simd.VectorPatch (Env Machine)
open Simd.VectorMixed (execute execute_ld execute_sd index)

private theorem index_iff {x : Word} {p : Nat} :
    index x = some p ↔ Simd.Ram p ∧ x.toNat = GP_VA + 8*p := by
  constructor
  · intro hit
    dsimp only [index] at hit
    split at hit
    · rename_i ok
      cases hit
      refine ⟨ok.2.2,?_⟩
      unfold GP_VA at *
      omega
    · contradiction
  · rintro ⟨ram,addr⟩
    simp only [index,addr,Nat.add_sub_cancel_left,Nat.mul_div_cancel_left _ (by decide : 0 < 8)]
    exact ite_eq_left ⟨Nat.le_add_right ..,by unfold GP_VA; omega,ram⟩

private theorem scalar_word (d : Boot.Input) (c : CPU) (a : Nat) {p : Nat} {w : Word} :
    index ((c.project d).rd a) = some p ∧ (c.project d).vec.mem p = some w ↔
    Simd.Ram p ∧ d.backed p = true ∧ (c.rd a).toNat = GP_VA + 8*p ∧
      BitVec.ofNat 64 (readLE c.ram (wordPA p) 8) = w := by
  change index (c.rd a) = some p ∧ d.data c.ram p = some w ↔ _
  rw [index_iff]
  unfold Boot.Input.data
  constructor
  · rintro ⟨⟨ram,addr⟩,hit⟩
    split at hit
    · rename_i supplied
      exact ⟨ram,supplied.2,addr,Option.some.inj hit⟩
    · contradiction
  · rintro ⟨ram,bk,addr,rfl⟩
    exact ⟨⟨ram,addr⟩,ite_eq_left ⟨ram,bk⟩⟩

variable {file : Artifact.Bytes} {d : Boot.Input} {t : NativeBootStub.State}
  {e : Env} {r a i j : Nat} {c u : CPU} {v : Machine}

theorem ld_project (start : Boot.Start file d t) (image : Resident file c.ram)
    (step : Exec d t e (.rv (.ld r a)) i c j u) :
    execute e i (c.project d) (.rv (.ld r a)) = some (j,u.project d) ∧ Resident file u.ram := by
  rcases step with ⟨rfl,pa,access,rfl⟩
  obtain ⟨p,ram,bk,addr,rfl⟩ := (access_iff start image).mp access
  obtain ⟨ix,read⟩ := (scalar_word d c a).mpr ⟨ram,bk,addr,rfl⟩
  refine ⟨?_,image⟩
  rw [execute_ld,ix,Option.bind_some,read,Option.map_some]
  rfl

theorem ld_lift (start : Boot.Start file d t) (image : Resident file c.ram)
    (step : execute e i (c.project d) (.rv (.ld r a)) = some (j,v)) :
    ∃ u, Exec d t e (.rv (.ld r a)) i c j u ∧ u.project d = v := by
  rw [execute_ld] at step
  obtain ⟨w,loaded,result⟩ := Option.map_eq_some_iff.mp step
  obtain ⟨p,ix,read⟩ := Option.bind_eq_some_iff.mp loaded
  obtain ⟨ram,bk,addr,rfl⟩ := (scalar_word d c a).mp ⟨ix,read⟩
  cases result
  exact ⟨_,⟨rfl,wordPA p,(access_iff start image).mpr ⟨p,ram,bk,addr,rfl⟩,rfl⟩,rfl⟩

theorem sd_project (start : Boot.Start file d t) (image : Resident file c.ram)
    (step : Exec d t e (.rv (.sd r a)) i c j u) :
    execute e i (c.project d) (.rv (.sd r a)) = some (j,u.project d) ∧ Resident file u.ram := by
  rcases step with ⟨rfl,pa,access,rfl⟩
  obtain ⟨p,ram,bk,addr,rfl⟩ := (access_iff start image).mp access
  obtain ⟨ix,read⟩ := (scalar_word d c a).mpr ⟨ram,bk,addr,rfl⟩
  refine ⟨?_,store_resident image start.fits ram (c.rd r).toNat⟩
  rw [execute_sd,ix,Option.bind_some,read,Option.map_some]
  exact congrArg (fun m => some (i+1,c.machine m)) (data_store d c.ram (c.rd r) ram bk).symm

theorem sd_lift (start : Boot.Start file d t) (image : Resident file c.ram)
    (step : execute e i (c.project d) (.rv (.sd r a)) = some (j,v)) :
    ∃ u, Exec d t e (.rv (.sd r a)) i c j u ∧ u.project d = v := by
  rw [execute_sd] at step
  obtain ⟨p,ix,atWord⟩ := Option.bind_eq_some_iff.mp step
  obtain ⟨_,read,result⟩ := Option.map_eq_some_iff.mp atWord
  obtain ⟨ram,bk,addr,_⟩ := (scalar_word d c a).mp ⟨ix,read⟩
  cases result
  exact ⟨_,⟨rfl,wordPA p,(access_iff start image).mpr ⟨p,ram,bk,addr,rfl⟩,rfl⟩,
    congrArg c.machine (data_store d c.ram (c.rd r) ram bk)⟩

end FormLang.Stage2.ProofVector.Live
