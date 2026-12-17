import FormLang.Stage2.HostedFileClean

/-!
# The commit decision of the file service

Inputs here are live registers after the stage comparison and raw packets.
`actions` records the entire reached suffix, including release even on a
failed rename, and a second stat only on the paths that reach cleanup.
The result of releasing the parent never affects the report.
-/
namespace FormLang.Stage2.HostedFile.Commit
open HostPort Clean
open NativeFileProtocol (Identity)

structure Info where
  mode : Nat
  parent : Nat
  fd : Nat
  size : Nat
  stage : Identity
  prior : Option Identity

def prior (s : St) : Option Identity :=
  if s.regs R.prior = 0 then none else some (s.regs R.dev,s.regs R.ino)

def info (s : St) : Info :=
  ⟨s.regs R.mode,s.regs R.parent,s.regs R.fd,s.regs R.size,stageId s,prior s⟩

structure Ready (s : St) : Prop where
  writing : 2 < s.regs R.mode
  mode : s.regs R.mode ≤ 5
  saved : s.regs R.created = 1

theorem Ready.nofollow {s : St} (h : Ready s) : s.regs R.mode ≠ 1 := by have := h.writing; omega

theorem Ready.of_regs {s t : St} (h : Ready s) (eq : t.regs = s.regs) : Ready t :=
  ⟨by rw [eq]; exact h.writing,by rw [eq]; exact h.mode,by rw [eq]; exact h.saved⟩

theorem info_eq {s t : St} (eq : t.regs = s.regs) : info t = info s := by
  simp only [info,stageId,prior,eq]

/-- ENOENT authorizes a rename only if there was *also* no prior entry.
All other failed lookups map to `none`, not to `some none`. -/
def agrees (old : Option Identity) (r : Reply) : Bool :=
  decide (LinuxMetadata.lookup r.rc r.fields = some old)

def eligible (a : Info) (o : CommitReplies) : Bool :=
  same a.stage o.sibling && agrees a.prior o.target

def ok (a : Info) (o : CommitReplies) (c : CleanReplies) : Bool :=
  c.close.rc == 0 && eligible a o && o.rename.rc == 0

theorem ok_iff (a : Info) (o : CommitReplies) (c : CleanReplies) :
    ok a o c = true ↔ c.close.rc = 0 ∧ o.sibling.regular = true ∧ o.sibling.fields.id = a.stage ∧
      LinuxMetadata.lookup o.target.rc o.target.fields = some a.prior ∧ o.rename.rc = 0 := by
  simp only [ok,eligible,same,agrees,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,and_assoc]

def cleanup (a : Info) (c : CleanReplies) := cleanupOps a.parent (some a.stage) c

def renameOps (a : Info) (o : CommitReplies) (c : CleanReplies) : List Action :=
  .meta (.rename a.parent (writeMode a.mode)) o.rename ::
    if o.rename.rc = 0 then releaseOps a.parent c else cleanup a c

def targetOps (a : Info) (o : CommitReplies) (c : CleanReplies) : List Action :=
  statActions (.target a.parent) o.target ++
    if agrees a.prior o.target then renameOps a o c else cleanup a c

def siblingOps (a : Info) (o : CommitReplies) (c : CleanReplies) : List Action :=
  statActions (.sibling a.parent) o.sibling ++
    if same a.stage o.sibling then targetOps a o c
    else if o.sibling.regular then releaseOps a.parent c else cleanup a c

def actions (a : Info) (o : CommitReplies) (c : CleanReplies) : List Action :=
  closeOps a.fd a.size c.close ++
    if c.close.rc = 0 then siblingOps a o c else cleanup a c

def renameReport (a : Info) (o : CommitReplies) (r : Report) : Report :=
  if o.rename.rc = 0 then ⟨1,a.size,0,r.missing⟩ else {r with error := 11}

def targetReport (a : Info) (o : CommitReplies) (r : Report) : Report :=
  if agrees a.prior o.target then renameReport a o r else r

def siblingReport (a : Info) (o : CommitReplies) (r : Report) : Report :=
  if same a.stage o.sibling then targetReport a o r else r

def result (a : Info) (o : CommitReplies) (c : CleanReplies) (r : Report) : Report :=
  if c.close.rc = 0 then siblingReport a o {r with error := 10} else r

/-- At this cut neither success nor a particular release/cleanup outcome
is required. `9` is the diagnostic left by the preceding readback phase. -/
theorem result_eq (a : Info) (o : CommitReplies) (c : CleanReplies) :
    result a o c (.fail 9) = if ok a o c then .success a.size else
      .fail (if c.close.rc ≠ 0 then 9 else if eligible a o then 11 else 10) := by
  by_cases closed : c.close.rc = 0
  · simp only [result,closed,ite_true,ok,beq_self_eq_true,Bool.true_and,ne_eq,not_true,ite_false,
      eligible,siblingReport,targetReport,renameReport,Bool.and_eq_true,beq_iff_eq]
    split <;> rename_i sameId
    · simp only [sameId,true_and]
      split <;> rename_i old
      · simp only [old,true_and]; split <;> rfl
      · simp only [old]; rfl
    · simp only [sameId]; rfl
  · simp only [result,ok,Bool.and_eq_true,beq_iff_eq,closed,false_and,ite_false,
      ne_eq,not_false_eq_true,ite_true]

end FormLang.Stage2.HostedFile.Commit
