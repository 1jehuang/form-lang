import FormLang.Stage2.NativeFrontend
import FormLang.Stage2.Validated
import FormLang.Stage2.NativeSeedProof

/-! Production source agreement. The checked frontend is inside the *same*
loaded compiler as the translator. No host prefix scan is a hypothesis. -/
namespace FormLang.Stage2.NativeBootstrap
open Isa SelfHost SelfHost.Stage1 Front Backend.Rv64

def Loaded (cs : List Nat) (s : MSt) : Prop :=
  (∀ c ∈ cs, c ≠ 0) ∧ cs.length ≤ Resource.maxText ∧ At s.mem TXT (cs ++ [0])

def Admitted (cs : List Nat) : Prop := (parse cs).isSome = true ∧ Validated.WordsFit cs

def FetchRun (s : MSt) (pc : Nat) (t : MSt) (cost : Cost Res) : Prop :=
  StepsF (fetchW (loadImg s.mem OUT (assemble seedCode)) OUT seedCode.length) 0 s pc t cost

private theorem status {cs s} (input : Loaded cs s) :
    Runs (Sys.gen Validated.check) s fun mid => mid.mem = s.mem ∧
      (mid.regs 23 = 0 ↔ Admitted cs) := by
  obtain ⟨hz,len,hin⟩ := input
  apply Validated.check_spec cs hz s hin
  unfold TXT IN; unfold Resource.maxText at len; omega

/-- Rejected texts terminate at the end of the whole compiler. -/
theorem reject_all {cs s} (input : Loaded cs s) (bad : ¬Admitted cs) :
    ∃ out c, FetchRun s seedCode.length out c ∧ out.mem LENW = 0 ∧
      out.mem (NativePass.elf-1) = 0 := by
  obtain ⟨out,_,ev,post⟩ := reject_status s ((status input).mono fun _ h hz => bad (h.2.mp hz))
  exact ⟨out,_,source_to_binary ev OUT,post⟩

def entryPC := (compile (entry (compile body).length)).length

private theorem enter {s t c} (h : Eval (entry (compile body).length) s t c) :
    Steps seedCode 0 s entryPC t c := by
  have eq : seedCode = _ := linked
  have ha := codeAt_self seedCode
  rw [eq] at ha ⊢
  exact (compile_correct h ha.left).cast rfl (by rw [Int.zero_add]; rfl) rfl

/-- On success the loaded compiler reaches its real translation entry with
precisely the reference image, not merely the same serialized length. -/
theorem accepted {cs s p} (input : Loaded cs s) (hp : parse cs = some p)
    (fit : Validated.WordsFit cs) : ∃ out c, Steps seedCode 0 s entryPC out c ∧ Ready p out := by
  have good : Admitted cs := ⟨by rw [hp]; rfl,fit⟩
  obtain ⟨out,_,ev,post⟩ := accept_status hp input.1 s input.2.2 input.2.1
    ((status input).mono fun _ h => ⟨h.1,h.2.mpr good⟩) (compile body).length
  exact ⟨out,_,enter ev,post⟩

/-- Total for every framed source, including malformed prefixes, raw records
and out-of-range numerals. Success stops before the first backend instruction. -/
theorem agreement {cs s} (input : Loaded cs s) :
    (∃ p out c, parse cs = some p ∧ Validated.WordsFit cs ∧ FetchRun s entryPC out c ∧
      Ready p out ∧ ∀ w ∈ assemble (compile p), w < 2^64) ∨
    (¬Admitted cs ∧ ∃ out c, FetchRun s seedCode.length out c ∧ out.mem LENW = 0 ∧
      out.mem (NativePass.elf-1) = 0) := by
  by_cases good : Admitted cs
  · obtain ⟨p,hp⟩ := Option.isSome_iff_exists.mp good.1
    obtain ⟨out,c,run,ready⟩ := accepted input hp good.2
    exact .inl ⟨p,out,c,hp,good.2,StepsF.of_steps (fetchW_load _ _ _) run,ready,
      Resource.image_words hp good.2 input.2.1⟩
  · exact .inr ⟨good,reject_all input good⟩

private theorem join_steps {a b : List Instr} {s mid out c k}
    (pre : Steps (a ++ b) 0 s a.length mid c) (post : Steps b 0 mid b.length out k) :
    Steps (a ++ b) 0 s (a ++ b).length out (c+k) := by
  have h := post.shift (codeAt_self (a ++ b)).right
  exact pre.trans (h.cast (by simp) (by simp) rfl)

/-- Link any proved backend postcondition to the actual fetched compiler. -/
theorem compile_to {cs s p} (input : Loaded cs s) (hp : parse cs = some p)
    (fit : Validated.WordsFit cs) {Q : MSt → Prop}
    (backend : ∀ mid, Ready p mid → ∃ out k, Steps (compile body) 0 mid
      (compile body).length out k ∧ Q out) : ∃ out c, FetchRun s seedCode.length out c ∧ Q out := by
  obtain ⟨mid,c,pre,h⟩ := accepted input hp fit
  obtain ⟨out,k,post,result⟩ := backend mid h
  refine ⟨out,c+k,StepsF.of_steps (fetchW_load _ _ _) ?_,result⟩
  have eq : seedCode = _ := linked
  rw [eq] at pre ⊢
  exact join_steps pre post

end FormLang.Stage2.NativeBootstrap
