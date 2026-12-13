import FormLang.Sys.TsoControlFence
import FormLang.Sys.TsoPrefix

/-! Every interleaving of guarded static-PC programs is a source interleaving
up to stutters, including guard stalls and separately visible FIFO flushes.
The reverse direction is not claimed: fences may exclude source outcomes. -/
namespace FormLang.Sys.Tso.Control.Fence

def instrument (u : Cpu) : Cpu := {u with image := place u.image,pc := 2*u.pc}

def transform (s : Machine) : Machine := {s with cpus := s.cpus.map instrument}

def erase (p : List Instr) (u : Cpu) : Cpu := {u with image := p,pc := u.pc / 2}

private theorem project_local {p u m v n} (img : u.image = place p) (step : Local u m v n) :
    (erase p u = erase p v ∧ m = n) ∨ Local (erase p u) m (erase p v) n := by
  cases step with
  | flush => exact .inr .flush
  | @effect code pc r buf mem o r' b' mem' fetch run =>
    change code = _ at img; subst code
    obtain ⟨i,hi,⟨rfl,eq⟩ | ⟨rfl,eq⟩⟩ := slots fetch
    · split at eq <;> cases eq
      cases buf <;> cases run
      left; simp [erase,show (2*i+1)/2 = i by omega]
    · cases h : p[i] <;> rw [h,relocate] at eq <;> cases eq
      simp only [erase,show (2*i+1)/2 = i by omega,show (2*i+1+1)/2 = i+1 by omega]
      exact .inr (.effect ((List.getElem?_eq_getElem hi).trans (congrArg some h)) run)
  | @branch code pc r buf mem a target fetch =>
    change code = _ at img; subst code
    obtain ⟨i,hi,⟨rfl,eq⟩ | ⟨rfl,eq⟩⟩ := slots fetch
    · split at eq <;> cases eq
    · cases h : p[i] <;> rw [h,relocate] at eq <;> cases eq
      rename_i dst
      have pcEq : (if r a = 0 then 2*dst else 2*i+1+1)/2 = (if r a = 0 then dst else i+1) := by
        split <;> omega
      simp only [erase,show (2*i+1)/2 = i by omega,pcEq]
      exact .inr (.branch ((List.getElem?_eq_getElem hi).trans (congrArg some h)))
  | @jump code pc r buf mem target fetch =>
    change code = _ at img; subst code
    obtain ⟨i,hi,⟨rfl,eq⟩ | ⟨rfl,eq⟩⟩ := slots fetch
    · split at eq <;> cases eq
      left; simp [erase,show (2*i+1)/2 = i by omega]
    · cases h : p[i] <;> rw [h,relocate] at eq <;> cases eq
      simp [erase,show (2*i+1)/2 = i by omega]
      exact Or.inr (.jump ((List.getElem?_eq_getElem hi).trans (congrArg some h)))

structure Projects (s t : Machine) : Prop where
  memory : s.mem = t.mem
  length : s.cpus.length = t.cpus.length
  cpu : ∀ i (hs : i < s.cpus.length) (ht : i < t.cpus.length),
    t.cpus[i].image = place s.cpus[i].image ∧ s.cpus[i] = erase s.cpus[i].image t.cpus[i]

theorem initial (s : Machine) : Projects s (transform s) := by
  refine ⟨rfl,by simp [transform],?_⟩
  intro i hs ht
  simp [transform,instrument,erase]

def Sample (a b : Machine) := a = b ∨ Step a b

theorem project_step {s t v} (p : Projects s t) (act : Step t v) :
    ∃ u, Sample s u ∧ Projects u v := by
  obtain ⟨i,ht,y,n,localStep,rfl⟩ := act
  have hs : i < s.cpus.length := p.length.symm ▸ ht
  obtain ⟨img,eq⟩ := p.cpu i hs ht
  let z := erase s.cpus[i].image y
  have proj : Projects ⟨s.cpus.set i z,n⟩ ⟨t.cpus.set i y,n⟩ := by
    refine ⟨rfl,by simp [p.length],?_⟩
    intro j hj hk
    simp only [List.length_set] at hj hk
    by_cases e : i = j
    · subst j
      simp only [List.getElem_set_self]
      exact ⟨localStep.image.trans img,rfl⟩
    · simpa only [List.getElem_set_ne e] using p.cpu j hj hk
  refine ⟨_,?_,proj⟩
  rcases project_local img localStep with ⟨stutter,mem⟩ | step
  · have same : z = s.cpus[i] := (eq.trans stutter).symm
    exact .inl (by simp [same,← mem,← p.memory])
  · exact .inr ⟨i,hs,z,n,by rw [p.memory,eq]; exact step,rfl⟩

/-- One coherent source trace for every guarded trace, preserving all
intermediate shared memory, registers, FIFO contents and original PCs. -/
theorem trace {s t ts} (p : Projects s t) (run : Prefix.Trace Step t ts) :
    ∃ ss, Prefix.Trace Sample s ss ∧ Prefix.Aligned Projects ss ts := by
  induction run generalizing s with
  | stop => exact ⟨_,.stop _,.cons p .nil⟩
  | next act _ ih =>
    obtain ⟨u,step,rel⟩ := project_step p act
    obtain ⟨_,path,matchTail⟩ := ih rel
    exact ⟨_,.next step path,.cons p matchTail⟩

theorem refinement {s t} (run : Run (transform s) t) : ∃ u, Run s u ∧ Projects u t := by
  suffices ∀ a b, Run a b → ∀ c, Projects c a → ∃ u, Run c u ∧ Projects u b from
    this _ _ run _ (initial s)
  intro a b h
  induction h with
  | refl => exact fun c p => ⟨c,.refl _,p⟩
  | step act _ ih =>
    intro c p
    obtain ⟨d,step,rel⟩ := project_step p act
    obtain ⟨u,tail,final⟩ := ih d rel
    rcases step with rfl | step
    · exact ⟨u,tail,final⟩
    · exact ⟨u,.step step tail,final⟩

end FormLang.Sys.Tso.Control.Fence
