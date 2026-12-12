import FormLang.Sys.KCapstone2
import FormLang.Stage2.Bootstrap

/-! Carry the translating kernel from instruction-list semantics to actual
fetch/decode of the self-hosted Form word image. Code memory is immutable and
separate from data. This does not identify this image with the paired x86 ELF. -/
namespace FormLang.Sys.KImage
open Isa Kernel Syscall KCapstone KCapstone2 SelfHost Front Stage2
open FormLang.Tenancy.Spec (Op S purge)

abbrev Memory := Nat → Nat

def Valid (code : Memory) (s : Stmt) := At code OUT (assemble (compile s))

def Execute (code : Memory) (s : Stmt) (x y : MSt) (c : Cost Res) :=
  StepsF (fetchW code OUT (compile s).length) 0 x (compile s).length y c

/-- Execution reads the supplied image, not a reassembled copy. -/
theorem execution {code s x y c} (valid : Valid code s) :
    Execute code s x y c ↔ Steps (compile s) 0 x (compile s).length y c := by
  have eq : fetchW code OUT (compile s).length = fetch (compile s) := by
    have loaded := Stage2.load_at valid
    exact funext fun pc => by simpa only [loaded] using fetchW_load code OUT (compile s) pc
  unfold Execute
  rw [eq]
  suffices ∀ {a b : Int}, StepsF (fetch (compile s)) a x b y c → Steps (compile s) a x b y c from
    ⟨this, StepsF.of_steps (fun _ => rfl)⟩
  intro a b path
  induction path with
  | refl => exact .refl
  | step h e _ ih => exact .step h e ih

variable {N KF PO VS u : Nat} {pt own : Memory} {code : Memory}

inductive History (code : Memory) (N KF PO VS : Nat) (pt own : Memory) (u : Nat) :
    List (Nat × Op) → MSt → List (Nat × Cost Res) → Prop where
  | nil (s) : History code N KF PO VS pt own u [] s []
  | sys {v o t s s' c L} : s.mem CUR = rec v → Execute code (kcall2 KF PO VS) (arm o s) s' c →
      History code N KF PO VS pt own u t s' L → History code N KF PO VS pt own u
        ((v,o)::t) s ((if v = u then [(s'.regs RES,c)] else []) ++ L)
  | kernel {t s s' c L} (p : Stmt) (image : Memory) : Valid image p → Execute image p s s' c →
      KOnly2 N PO VS pt own s s' → History code N KF PO VS pt own u t s' L →
      History code N KF PO VS pt own u t s L

theorem history_iff {xs s L} (ok : Valid code (kcall2 KF PO VS)) :
    History code N KF PO VS pt own u xs s L ↔ Run2 N KF PO VS pt own u xs s L := by
  constructor
  · intro path
    induction path with
    | nil => exact .nil _
    | sys h e _ ih => exact .sys h ((execution ok).mp e) ih
    | kernel p _ v e h _ ih => exact .kev p ((execution v).mp e) h ih
  · intro path
    induction path with
    | nil => exact .nil _
    | sys h e _ ih => exact .sys h ((execution ok).mpr e) ih
    | kev p e h _ ih =>
      have valid : Valid (loadImg (fun _ => 0) OUT (assemble (compile p))) p := by
        intro i hi
        simp [loadImg, hi, getElem!_pos]
      exact .kernel p _ valid ((execution valid).mpr e) h ih

theorem capstone (valid : Valid code (kcall2 KF PO VS)) (layout : Layout2 N KF PO VS pt own)
    (P : Nat) {xs s L R} (users : Users N xs) (inv : Inv2 N PO VS pt own s.mem s)
    (full : History code N KF PO VS pt own u xs s L)
    (solo : History code N KF PO VS pt own u (purge u xs) s R) :
    L = R ∧ L.map Prod.snd = (purge u (xlate s.mem pt VS xs)).map
      (fun p => kcost2 p.2 (decide (own (opAddr p.2) = u))) := by
  have f := (history_iff valid).mp full
  exact ⟨kernel_ni2 _ _ _ _ P _ _ layout u xs s users inv f ((history_iff valid).mp solo),
    kernel_obs2 _ _ _ _ P _ _ layout u xs s users inv f⟩

/-- Compilation on the output of the previous text compiler. -/
theorem compile_handler (compiler : Memory) (ok : Valid compiler pipeline)
    (cs : List Nat) (parsed : parse cs = some (kcall2 KF PO VS))
    (nz : ∀ c ∈ cs, c ≠ 0) (s : MSt) (input : At s.mem TXT (cs ++ [0]))
    (size : TXT + cs.length < IN) :
    ∃ t c, Execute compiler pipeline s t c ∧ Valid t.mem (kcall2 KF PO VS) ∧
      t.mem LENW = OUT + (assemble (compile (kcall2 KF PO VS))).length := by
  obtain ⟨t,c,ev,post⟩ := pipeline_with_length cs _ parsed nz s input size
  exact ⟨t,c,(execution ok).mpr (compile_run ev),post⟩
end FormLang.Sys.KImage
