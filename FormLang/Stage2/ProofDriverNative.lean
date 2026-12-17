import FormLang.Stage2.ProofAudited
import FormLang.Stage2.TermParserGuest
import FormLang.Stage2.LogicPreflight

/-!
# One trace for the six Linux proof slots

Every seen job calls exactly its parser. Only after the driver accepts
that frame is a checker observation used. The replay test checks arithmetic
on those traces, not correct parsing, valid claims, or successful verification.
Slot 10 has intentional wrapping shifts, so its check is restricted to the
ordinary additions. Slots 13 and 15 need no arithmetic assumption.
-/
namespace FormLang.Stage2.ProofDriver
open ProofJobs (Job)
open Artifact (Bytes)
open LinuxExec (Entry Steps view returnIP)
open LinuxSeed (address imageBase)

structure Trace where
  parse : Job → Invocation
  check : Job → Invocation

/-- Registers, actual staged arguments and full return observations.
No checker invocation for an unguarded or malformed parser frame. -/
structure Invoked (seed : Bytes) (h : RAM) (io : Ports) (t : Trace) : Prop where
  parse : ∀ j ∈ (run h io).seen,
    let r := t.parse j
    Entry r.window r.initial ∧ Same (view r.window r.initial).mem (parserInput h j) ∧
      address seed (parser j.kind) = some (imageBase + r.start) ∧
      Steps seed r.window.env r.start r.initial returnIP r.final r.count ∧
      Same (parsed h io j) (view r.window r.final).mem
  check : NativeCalls seed h io t.check

namespace Invocation

def clear (seed : Bytes) (r : Invocation) :=
  TermGuest.checkAdds seed r.window.env r.count r.start r.initial

def wrap (seed : Bytes) (r : Invocation) :=
  TermGuest.Wrapped seed r.window.env r.start r.initial r.count r.final

def parserOK (seed : Bytes) (j : Job) (r : Invocation) :=
  if j.kind = 3 then TermParserGuest.checkAdds r.count (view r.window r.initial)
  else r.clear seed

end Invocation

def Trace.clean (t : Trace) (seed : Bytes) (h : RAM) (io : Ports) : Bool :=
  (run h io).seen.all fun j => (t.parse j).parserOK seed j &&
    (if j.kind = 3 ∧ precheck h io j = 0 then (t.check j).clear seed else true)

/-- A failed arithmetic check identifies the precise run and native
instruction, rather than merely the source of an unsuccessful proof. -/
def Trace.overflow (t : Trace) (seed : Bytes) (h : RAM) (io : Ports) : Prop :=
  (∃ j ∈ (run h io).seen, (t.parse j).wrap seed ∧
    (j.kind = 3 → let r := t.parse j
                  TermParserGuest.UnexpectedCarry seed r.window r.initial r.start r.count r.final)) ∨
  Carry seed h io t.check

variable {seed : Bytes} {h : RAM} {io : Ports} {t : Trace} {j : Job}

theorem Trace.clean_iff : t.clean seed h io = true ↔
    (∀ j ∈ (run h io).seen, (t.parse j).parserOK seed j = true) ∧
    (∀ j, Called h io j → j.kind = 3 → (t.check j).clear seed = true) := by
  simp only [clean,List.all_eq_true,Bool.and_eq_true]
  constructor
  · intro all
    refine ⟨fun j hit => (all j hit).1,fun j call term => ?_⟩
    simpa only [ite_eq_left (And.intro term call.2)] using (all j call.1).2
  · rintro ⟨p,c⟩ j hit
    refine ⟨p j hit,?_⟩
    split
    · rename_i yes; exact c j ⟨hit,yes.2⟩ yes.1
    · rfl

private theorem wrap_fails {r : Invocation} (ok : LinuxSeed.verify seed = true)
    (run : Steps seed r.window.env r.start r.initial returnIP r.final r.count)
    (bad : r.wrap seed) : r.clear seed = false := by
  obtain ⟨_,_,_,_,_,path,add,carry,_⟩ := bad
  exact (TermGuest.checkAdds_failure ok run).mpr ⟨_,_,_,path,add,carry⟩

theorem Invoked.failure (calls : Invoked seed h io t) (ok : LinuxSeed.verify seed = true) :
    t.clean seed h io = false ↔ t.overflow seed h io := by
  rw [Bool.eq_false_iff,ne_eq,Trace.clean_iff]
  constructor
  · intro bad
    by_cases parse : ∀ j ∈ (run h io).seen, (t.parse j).parserOK seed j = true
    · right
      apply Classical.byContradiction
      intro no
      apply bad
      refine ⟨parse,fun j call term => ?_⟩
      rw [← Bool.not_eq_false]
      exact fun fail => no
        ⟨j,call,term,TermGuest.wrap_of_check (calls.check j call).2.2.2.1 fail⟩
    left
    obtain ⟨j,hj⟩ := Classical.not_forall.mp parse
    obtain ⟨hit,fail⟩ := Classical.not_forall.mp hj
    obtain ⟨entry,_,addr,run,_⟩ := calls.parse j hit
    rw [Invocation.parserOK] at fail
    split at fail
    · rename_i term
      rw [term] at addr
      have badAdd := (TermParserGuest.checkAdds_failure ok entry addr run).mp (Bool.eq_false_iff.mpr fail)
      exact ⟨j,hit,badAdd.wrapped,fun _ => badAdd⟩
    · rename_i no
      exact ⟨j,hit,TermGuest.wrap_of_check run (Bool.eq_false_iff.mpr fail),fun eq => (no eq).elim⟩
  · rintro (⟨j,hit,bad,ordinary⟩|⟨j,call,term,bad⟩) ⟨p,c⟩
    · obtain ⟨entry,_,addr,run,_⟩ := calls.parse j hit
      have clean := p j hit
      rw [Invocation.parserOK] at clean
      split at clean
      · rename_i term
        rw [term] at addr
        exact Bool.false_ne_true (((TermParserGuest.checkAdds_failure ok entry addr run).mpr
          (ordinary term)).symm.trans clean)
      · exact Bool.false_ne_true (((wrap_fails ok run bad)).symm.trans clean)
    · have run := (calls.check j call).2.2.2.1
      exact Bool.false_ne_true (((wrap_fails ok run bad)).symm.trans (c j call term))


/-- The monitored calls needed for the audit. Retaining the trace index
prevents checking a different run with the same verdict. -/
structure Monitored (seed : Bytes) (h : RAM) (io : Ports) (t : Trace) : Prop where
  native : Invoked seed h io t
  clean : t.clean seed h io = true

theorem Monitored.checkers (calls : Monitored seed h io t) : CheckedCalls seed h io := by
  intro j seen
  obtain ⟨entry,inp,addr,path,out⟩ := calls.native.check j seen
  exact ⟨_,_,_,_,_,entry,inp,(Trace.clean_iff.mp calls.clean).2 j seen,addr,path,out⟩

theorem Monitored.terms (calls : Monitored seed h io t) (verified : LinuxSeed.verify seed = true) :
    TermParserCalls seed h io := by
  intro j hit kind
  obtain ⟨entry,inp,addr,path,out⟩ := calls.native.parse j hit
  have safe := (Trace.clean_iff.mp calls.clean).1 j hit
  rw [Invocation.parserOK,ite_eq_left kind] at safe
  refine ⟨_,_,_,_,_,entry,inp,?_,addr,path,out⟩
  rw [kind] at addr
  exact (TermParserGuest.checkAdds_iff verified entry addr path).mp safe

theorem Monitored.logic (calls : Monitored seed h io t) : LogicCalls seed h io := by
  intro j hit kind
  obtain ⟨entry,inp,addr,path,out⟩ := calls.native.parse j hit
  have safe := (Trace.clean_iff.mp calls.clean).1 j hit
  rw [Invocation.parserOK,ite_eq_right (by omega)] at safe
  exact ⟨_,_,_,_,_,entry,inp,safe,addr,path,out⟩

theorem Monitored.affine (calls : Monitored seed h io t) (verified : LinuxSeed.verify seed = true) :
    AffineCalls seed h io := by
  intro j hit kind
  obtain ⟨entry,inp,addr,path,out⟩ := calls.native.parse j hit
  have safe := (Trace.clean_iff.mp calls.clean).1 j hit
  rw [Invocation.parserOK,ite_eq_right (by omega)] at safe
  refine ⟨_,_,_,_,_,entry,inp,?_,addr,path,out⟩
  rw [kind] at addr
  obtain ⟨_,g⟩ := (AffineParserGuest.verified_guest verified).2
  exact (g.at_address addr).safe_of_check verified entry.rel path safe

variable {files : ProofGate.Files} {big : Bool} {p : ProofSource.Plan}

theorem Monitored.corresponds (calls : Monitored seed h io t) (verified : LinuxSeed.verify seed = true)
    (src : ProofGate.From big files p) (input : Input h p.emit) (ok : verdict h io = 1) :
    Corresponds h io p :=
  AffineParserGuest.driver_corresponds (calls.affine verified) verified ok
    (calls.logic.preflight verified src input ok)
    ((calls.terms verified).preflight verified src input ok)

/-- The separate source check is redundant on this domain. This does not
identify the verdict with *unconditional* replay: a fail-stop driver may
have only a proper prefix of a transcript. -/
theorem Monitored.authorized (calls : Monitored seed h io t) (verified : LinuxSeed.verify seed = true)
    (src : ProofGate.From big files p) (input : Input h p.emit) :
    authorize h io p = true ↔ verdict h io = 1 := by
  rw [authorize,Bool.and_eq_true,beq_iff_eq,corresponds_iff]
  exact ⟨And.left,fun ok => ⟨ok,calls.corresponds verified src input ok⟩⟩

theorem Monitored.passed (calls : Monitored seed h io t) (verified : LinuxSeed.verify seed = true)
    (profile : large (h 12012) = big) (src : ProofGate.From big files p) (input : Input h p.emit)
    (ok : verdict h io = 1) : ProofGate.Passed big p (snapshot h) (transcript h io p.emit.language) :=
  ProofDriver.passed verified profile src input (calls.checkers.returned verified)
    (calls.corresponds verified src input ok) ok

end FormLang.Stage2.ProofDriver
