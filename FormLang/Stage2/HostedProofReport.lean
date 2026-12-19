import FormLang.Stage2.HostedProofReportError
import FormLang.Stage2.HostedProofReportPrint

/-! Slot 21 returns. `parse_error` and `check_error` stop with an indexed
host position and no events. `accepted` advances the count before testing
silent mode. Otherwise it constructs the suffix and reports every name. -/
namespace FormLang.Stage2.HostedProof.Report
open SelfHost SelfHost.Stage1 ProofDriver ProofJobs

variable {h : RAM} {j : Job} {a n kind : Nat} {s : St}

private def counted (s : St) : St :=
  store (setReg s R.checked (s.regs R.checked + s.regs R.count)) 12006 0

private theorem count (ctx : Context h j a n) (pre : Active h j a n s) :
    Run B.accepted s (B.accepted.drop 2) (counted s) [] ∧
    Next h (nextAt a j) (n + j.names.length) (counted s) := by
  have regs := pre.live.regs
  have sum : s.regs R.checked + s.regs R.count = n + j.names.length := by
    rw [regs.checked,pre.live.count]
  have bound : s.regs R.checked + s.regs R.count < 2^64 := by
    have := ctx.count
    have := ctx.layout.count
    omega
  refine ⟨Run.assign ⟨trivial,trivial,bound⟩ (Run.store (show 12006 ≠ 9999 by decide)
    trivial trivial (show 12006 < 33554432 by decide) Run.refl),
    pre.live.keep.transport ?_,pre.live.clear.transport ?_,
    ⟨sum,regs.base,regs.end,regs.image,regs.size,regs.budget⟩,pre.job⟩
  · intro i hi
    unfold Protected at hi
    exact ite_eq_right (show i ≠ 12006 by omega)
  · intro i hi
    exact ite_eq_right (show i ≠ 12006 by omega)

private def withSuffix (s : St) (kind : Nat) : St := serve s (write s.mem 12112 (suffix kind))

private theorem literal {p : Code} {t : St} {addr value : Fin (2^64)}
    (off : addr.val ≠ 9999) (small : addr.val < 33554432)
    (tail : Run p (store s addr.val value.val) B.report t []) :
    Run (.scalar (.store (.lit addr) (.lit value)) :: p) s B.report t [] :=
  Run.store off trivial trivial small tail

private theorem writeTerm (s : St) : Run B.term_suffix s B.report (withSuffix s 3) [] := by
  iterate 5 refine literal (by decide) (by decide) ?_
  exact Run.jump (l := .report) Run.refl

private theorem writeLogic (s : St) : Run B.logic_suffix s B.report (withSuffix s 4) [] := by
  iterate 6 refine literal (by decide) (by decide) ?_
  exact Run.jump (l := .report) Run.refl

private theorem writeAffine (s : St) : Run B.affine_suffix s B.report (withSuffix s 5) [] := by
  iterate 7 refine literal (by decide) (by decide) ?_
  exact Run.jump (l := .report) Run.refl

private theorem choose (loud : s.mem 79 ≠ 1) (reg : s.regs R.kind = kind)
    (tag : 3 ≤ kind ∧ kind ≤ 5) :
    Run (B.accepted.drop 2) s B.report (withSuffix s kind) [] := by
  refine Run.no (decide_eq_false loud) ⟨trivial,show 79 < 33554432 by decide⟩ trivial ?_
  by_cases term : kind = 3
  · rw [term] at reg ⊢
    exact Run.yes (l := .term_suffix) (decide_eq_true reg) trivial trivial (writeTerm s)
  refine Run.no (decide_eq_false (show s.regs R.kind ≠ 3 by omega)) trivial trivial ?_
  by_cases logic : kind = 4
  · rw [logic] at reg ⊢
    exact Run.yes (l := .logic_suffix) (decide_eq_true reg) trivial trivial (writeLogic s)
  have affine : kind = 5 := by omega
  rw [affine] at reg ⊢
  exact Run.no (decide_eq_false (show s.regs R.kind ≠ 4 by omega)) trivial trivial (writeAffine s)

private theorem prepared (next : Next h a n s) (kind : Nat) :
    Next h a n (initial (withSuffix s kind)) := by
  have size : (suffix kind).length ≤ 7 := by
    unfold suffix
    split
    · decide
    · split <;> decide
  have regs := next.regs
  refine ⟨next.keep.transport ?_,next.clear.transport ?_,
    ⟨regs.checked,regs.base,regs.end,regs.image,regs.size,regs.budget⟩,next.job⟩
  · intro i hi
    unfold Protected at hi
    exact write_out (by omega)
  · intro i hi
    exact write_out (.inl (by omega))

/-- No condition on the incoming error word or on the silent flag. The
printed trace describes returning writes, not availability of host I/O. -/
theorem accepted (ctx : Context h j a n) (pre : Active h j a n s) :
    ∃ t logs, Run B.accepted s B.next_job t logs ∧ Reports h j a logs ∧
      Next h (nextAt a j) (n + j.names.length) t ∧ SameResults s.mem t.mem := by
  obtain ⟨head,next⟩ := count ctx pre
  have countedSame : SameResults s.mem (counted s).mem := by
    intro i hi
    unfold ResultCell at hi
    exact ite_eq_right (show i ≠ 12006 by omega)
  have flag := next.keep.same 79 (by unfold Protected; decide)
  by_cases quiet : h 79 = 1
  · refine ⟨counted s,[],Run.silentThen head ?_,?_,next,countedSame⟩
    · exact Run.yes (l := .next_job) (decide_eq_true (flag.trans quiet))
        ⟨trivial,show 79 < 33554432 by decide⟩ trivial Run.refl
    · rw [Reports,ite_eq_left quiet]
  have loud : (counted s).mem 79 ≠ 1 := by rw [flag]; exact quiet
  have suffixPath := choose loud pre.live.kind ctx.tag
  let t := withSuffix (counted s) j.kind
  have suffixSame : SameResults (counted s).mem t.mem := by
    intro i hi
    unfold ResultCell at hi
    exact write_out (.inl (by omega))
  have ready := prepared next j.kind
  obtain ⟨start,cur⟩ := beginReport (s := t) ctx ready.keep pre.live.names pre.text
  have zero : t.mem 12006 = 0 := (write_out (m := (counted s).mem) (addr := 12112)
    (w := suffix j.kind) (i := 12006) (.inl (by decide))).trans rfl
  obtain ⟨u,es,path,printed,post,printSame⟩ := printNames cur ctx.nonempty ready zero pre.live.kind ctx.tag write_at
  refine ⟨u,es,Run.silentThen head (Run.silentThen suffixPath (Run.silentThen start path)),?_,post,
    countedSame.trans (suffixSame.trans printSame)⟩
  rw [Reports,ite_eq_right quiet]
  change Printed j.kind (s.regs R.names) j.names es at printed
  rwa [pre.live.names] at printed

end FormLang.Stage2.HostedProof.Report
