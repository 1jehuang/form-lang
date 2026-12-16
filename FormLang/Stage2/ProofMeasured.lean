import FormLang.Stage2.ProofAcquired
import FormLang.Stage2.ProofPublication
import FormLang.Stage2.ProofUnifiedReceipt

/-! The pre-open gate reads the compiler's returned cells. It does not
parse the selected text a second time or compare the resulting bytes to a
recompiled file. For *either* compiler this test accepts exactly the same
bytes as independent replay from the stable source directory, including
at a failed compile, a rejected proof or a failed client check. -/
namespace FormLang.Stage2.ProofGate
open Artifact (Bytes)
open NativeBootstrap ProofSource
open ProofInbox
open HostFile (Request)

variable {seed bs : Bytes} {obs : Observations} {path : Path} {files : Files}
  {cs : List Nat} {p : Plan} {m : Nat → Nat} {t : Transcript} {r : Request}
  {e : Metadata.Inputs} {world : ProofInbox.Directory}

def measured (files : Files) (m : Nat → Nat) (n : Nat) (t : Transcript) (r : Request) :
    Option Bytes := do
  let p ← plan true files
  if check true p (view p m) t then
    let bs ← HostFile.candidate m n
    if r.check bs && HostFile.referenceOK r.ref bs then some bs else none
  else none

theorem measured_at {n} (src : From true files p) :
    measured files m n t r = some bs ↔
      Passed true p (view p m) t ∧ HostFile.candidate m n = some bs ∧
        r.check bs = true ∧ HostFile.referenceOK r.ref bs = true := by
  simp only [measured,plan_iff.mpr src,Option.bind_eq_bind,Option.bind_some]
  split
  · rename_i yes
    simp only [check_iff.mp yes,true_and,Option.bind_eq_some_iff]
    constructor
    · rintro ⟨b,cand,guard⟩
      split at guard
      · rename_i ok
        cases Option.some.inj guard
        exact ⟨cand,Bool.and_eq_true_iff.mp ok⟩
      · contradiction
    · rintro ⟨cand,ok⟩
      exact ⟨_,cand,ite_eq_left (Bool.and_eq_true_iff.mpr ok)⟩
  · rename_i no
    simp [← check_iff,no]

/-- The replay snapshot is obtained from the recorded ISA and payload in
memory, not from a successful authorization hypothesis. -/
theorem measured_iff (start : launch seed obs path = some (files,cs)) (run : Compilation cs m) :
    measured files m cs.length t r = some bs ↔ Permit seed obs path t r bs := by
  obtain ⟨_,_,p,src,input⟩ := launch_iff.mp start
  rw [measured_at src]
  constructor
  · rintro ⟨pass,cand,chk,ref⟩
    obtain ⟨ast,xs,build,rfl⟩ := run.iff.mp cand
    obtain ⟨record,done⟩ := run.result build
    have same : view p m = expected p ast xs := emitted record done build.lower build.size
    rw [same] at pass
    exact ⟨(receipt_at start src input build.parsed build.fit build.lower build.size).mpr
      ⟨pass,rfl⟩,chk,ref⟩
  · rintro ⟨proof,chk,ref⟩
    obtain ⟨q,ast,xs,h,build⟩ := receipt_build start proof
    cases src.unique h.source
    cases h.exact
    obtain ⟨record,done⟩ := run.result build
    have same : view p m = expected p ast xs := emitted record done build.lower build.size
    rw [same]
    exact ⟨h.passed,run.candidate build,chk,ref⟩

theorem Acquired.receiptAny (a : Acquired seed e world files cs) :
    ProofGate.receiptAny seed (regular world) e.path t bs = true ↔
      receipt seed (observations e.env) e.path t bs = true := by
  rw [(a.agree t).1 bs,checksAny,checks]
  constructor
  · rintro ⟨valid,fs,reads,ok⟩
    cases Option.some.inj (a.ideal.symm.trans reads)
    refine ⟨valid,_,a.ideal,?_⟩
    rcases verifyAny_iff.mp ok with scalar | vector
    · exact scalar
    obtain ⟨_,src,input⟩ := a.selection
    obtain ⟨_,_,v⟩ := ProofVector.source_of_verify vector
    exact (input.disjoint_vector src v).elim
  · rintro ⟨valid,fs,reads,pass⟩
    exact ⟨valid,fs,reads,verifyAny_iff.mpr (.inl pass)⟩

/-- A regular-directory authorization. It does not assume the compiler
return, the measured RAM test, or even a selected scalar source. -/
def Allowed (seed : Bytes) (world : ProofInbox.Directory) (path : Path) (t : Transcript)
    (r : Request) (bs : Bytes) : Prop :=
  receiptAny seed (regular world) path t bs = true ∧
    r.check bs = true ∧ HostFile.referenceOK r.ref bs = true

theorem Acquired.measured (a : Acquired seed e world files cs) (run : Compilation cs m) :
    ProofGate.measured files m cs.length t r = some bs ↔ Allowed seed world e.path t r bs := by
  rw [measured_iff a.started run,Allowed,a.receiptAny]
  exact ⟨fun h => ⟨h.proof,h.check,h.ref⟩,fun h => ⟨h.1,h.2.1,h.2.2⟩⟩

end FormLang.Stage2.ProofGate
