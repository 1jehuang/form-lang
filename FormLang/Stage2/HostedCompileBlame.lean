import FormLang.Stage2.HostedCompileOutcome
import FormLang.Stage2.HostedCompileBlameIndex
import FormLang.Stage2.HostPortPrintBounds

/-!
# The name bytes in a compiler checker diagnostic

Follow the actual proof call's first fault back to the job in the prepared
packet. Its selected heading field is above command and status scratch, in
the protected job buffer. The individual name cap comes from the resolved
source files, not from the larger combined job budget.
-/
namespace FormLang.Stage2.HostedCompile
open Artifact (Bytes)
open ProofSource (Plan)
open ProofGate (Files From)
open ProofJobs (Job Cells)
open ProofDriver (RAM wire locate locate_at)
open HostedProof (Context)
open SelfHost (At)
open SelfHost.Stage1 (At_append At_cons At_frame)

variable {seed : Bytes} {files : Files} {p : Plan} {s z : St} {ev : Event} {fuel : Nat}

namespace Blame
variable {h : RAM} {a n k : Nat} {j : Job} {front back : List Job}

private theorem job (stream : HostedProof.Stream h a n (front ++ j :: back)) :
    ∃ total, Context h j (a + (wire front).length) total := by
  induction front generalizing a n with
  | nil => exact ⟨n,stream.cut.1⟩
  | cons x xs ih =>
    obtain ⟨total,ctx⟩ := ih stream.cut.2
    rw [HostedProof.nextAt_eq,Nat.add_assoc,← List.length_append,← ProofDriver.wire_append] at ctx
    exact ⟨total,ctx⟩

private theorem heading (pre : List Cells) (name : Cells) (post : List Cells) :
    ∃ rest, [10].intercalate (pre ++ name :: post) =
      (pre.flatMap fun x => x ++ [10]) ++ (name ++ rest) := by
  induction pre with
  | nil =>
    cases post with
    | nil => exact ⟨[],by simp⟩
    | cons => exact ⟨_,by rw [List.nil_append,List.intercalate_cons_cons,List.append_assoc]; rfl⟩
  | cons x xs ih =>
    obtain ⟨rest,tail⟩ := ih
    refine ⟨rest,?_⟩
    rw [List.cons_append,List.intercalate_cons_of_ne_nil (by simp),tail,List.flatMap_cons]
    simp only [List.append_assoc]

private theorem selected {ns : List Cells} (idx : 0 < k ∧ k ≤ ns.length) :
    ∃ pre name post, ns = pre ++ name :: post ∧ k = pre.length + 1 := by
  have ne : ns.drop (k-1) ≠ [] := List.length_pos_iff.mp (by rw [List.length_drop]; omega)
  obtain ⟨name,post,rest⟩ := List.exists_cons_of_ne_nil ne
  exact ⟨ns.take (k-1),name,post,by rw [← rest,List.take_append_drop],by rw [List.length_take]; omega⟩

private theorem span (ctx : Context h j a n) (idx : 0 < k ∧ k ≤ j.names.length) :
    let pos := locate (a+1) k j.names
    ∃ name, name ∈ j.names ∧ pos.2 = name.length ∧ 1000000 ≤ pos.1 ∧
      pos.1 + name.length ≤ 2048576 ∧ At h pos.1 name := by
  obtain ⟨pre,name,post,names,num⟩ := selected idx
  obtain ⟨rest,splitHead⟩ := heading pre name post
  have data := (At_append.mp ctx.bytes).1
  have stop := ctx.text_bound
  rw [Job.heading,At_cons,names,splitHead,At_append,At_append] at data
  rw [HostedProof.textAt,Job.heading,names,splitHead,List.length_cons,List.length_append,
    List.length_append] at stop
  have := ctx.layout.end_bound
  have := ctx.layout.jobs
  have := ctx.lo
  rw [names,num,locate_at]
  exact ⟨name,List.mem_append_right _ (.head _),rfl,by dsimp; omega,by dsimp; omega,data.2.2.1⟩

private theorem checker (m : RAM) (bad : 60 ≤ Gate.result m) : m 12006 = 4 := by
  have := Gate.numbers (m 12007) (m 12008)
  unfold Gate.result Gate.failure at bad
  repeat' first | split at bad | omega

private theorem report (judged : Judged seed fuel p s z ev) (ok : LinuxSeed.verify seed = true)
    (src : From true files p) (bad : 60 ≤ z.mem 75) :
    ∃ j a n k, j ∈ p.emit.jobs ∧ Context ev.before j a n ∧ (0 < k ∧ k ≤ j.names.length) ∧
      (z.mem 12010,z.mem 12011) = locate (a+1) k j.names := by
  obtain ⟨_,front,j,back,f,jobs,_,failed,stop,_⟩ :=
    (judged.decision.{0} ok src).2.mp (by omega)
  have stream := HostedProof.Stream.initial
    (HostedProof.Layout.prepared judged.prepared.setup judged.prepared.input) judged.prepared.input
  rw [jobs] at stream
  obtain ⟨n,ctx⟩ := job stream
  obtain ⟨_,state,_,_,_,_,_,_,physical,reply⟩ := judged.driver.execution
  let pos := locate (ev.before 12000 + (wire front).length + 1) f.index j.names
  have status : At ev.after 12005 [0,f.error,f.kind,f.code,f.index,pos.1,pos.2] := by
    apply At_frame (m := state.mem)
    · simpa [ProofDriver.status,stop,ProofDriver.position,pos] using physical.observed.done.status
    intro i _ hi
    rw [reply]
    exact physical.result.ram i (Nat.lt_trans hi (show 12012 < LinuxSeed.hostWords by decide))
  have eq : z.mem 75 = Gate.result ev.after := congrFun judged.final 75
  have err : f.error = 4 := (status 1 (show 1 < 7 by decide)).symm.trans (checker ev.after (eq ▸ bad))
  have idx := index physical.observed.measured ok ctx.layout.bounded ctx.valid
    (by rw [stop]; exact List.mem_append_right front (.head _)) failed err
  refine ⟨j,_,n,f.index,by rw [jobs]; exact List.mem_append_right front (.head _),ctx,idx,?_⟩
  rw [judged.final]
  exact Prod.ext (status 5 (show 5 < 7 by decide)) (status 6 (show 6 < 7 by decide))

private theorem judged (run : Judged seed fuel p s z ev) (ok : LinuxSeed.verify seed = true)
    (src : From true files p) (bad : 60 ≤ z.mem 75) :
    0 < z.mem 12011 ∧ z.mem 12011 ≤ 131072 ∧ 12014 < z.mem 12010 ∧
      z.mem 12010 + z.mem 12011 ≤ LinuxSeed.hostWords ∧
      ∀ i, i < z.mem 12011 → z.mem (z.mem 12010 + i) < 256 := by
  obtain ⟨j,a,n,k,jobHit,ctx,idx,fields⟩ := report run ok src bad
  obtain ⟨name,hit,size,lo,hi,data⟩ := span ctx idx
  obtain ⟨nonempty,letters⟩ := ctx.letters hit
  have cap := HostPort.Print.name_cap src jobHit hit
  have addr : z.mem 12010 = (locate (a+1) k j.names).1 := congrArg Prod.fst fields
  have len : z.mem 12011 = name.length := (congrArg Prod.snd fields).trans size
  rw [addr,len]
  refine ⟨List.length_pos_iff.mpr nonempty,cap,by omega,by unfold LinuxSeed.hostWords; omega,?_⟩
  intro i inside
  rw [run.keep _ (by omega) (by unfold HostedProof.Protected; omega),data i inside]
  have := letters _ (List.getElem_mem inside)
  unfold HostedProof.Letter at this
  omega

end Blame

open ProofInbox (Root Directory)
open ProofInbox.Metadata (Inputs)

/-- The offending name read by the driver's diagnostic comes from the
protected job packet even after the proof command and gate return. -/
theorem Finished.blame {e : Inputs} {world : Directory} {r : Root} {es : List Event}
    (h : Finished seed fuel e world r files p s z es) (ok : LinuxSeed.verify seed = true)
    (bad : z.mem 75 = 60 ∨ z.mem 75 = 61) :
    0 < z.mem 12011 ∧ z.mem 12011 ≤ 131072 ∧ 12014 < z.mem 12010 ∧
      z.mem 12010 + z.mem 12011 ≤ LinuxSeed.hostWords ∧
      ∀ i, i < z.mem 12011 → z.mem (z.mem 12010 + i) < 256 := by
  cases h with
  | stopped _ stop =>
    have := stop.status
    simp only [List.mem_cons,List.not_mem_nil,or_false] at this
    omega
  | judged transaction =>
    obtain ⟨_,_,_,pre,⟨_,_,run⟩,_⟩ := transaction.chain
    exact Blame.judged run ok pre.source (by omega)

end FormLang.Stage2.HostedCompile
