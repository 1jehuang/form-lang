import FormLang.Stage2.HostedFileOpenScan
import FormLang.Stage2.HostedFilePhases
import FormLang.Stage2.HostedFileStat

/-!
# Slot 20: publication opening cut

This phase ends before either an error continuation or the first stage
write. Its schedule uses only the actual input and bounded reply packets.
An existing regular target blocks mode 5, while absence is accepted only
for ENOENT. Failed exclusive creation goes straight to `close_parent`,
never to the code that might unlink a name.
-/
namespace FormLang.Stage2.HostedFile.Open
open HostPort

/-- A regular target is replaceable except in exclusive mode. -/
def proceed (mode : Nat) (r : Reply) : Bool :=
  if r.regular then decide (mode ≠ 5) else decide (r.rc = Stat.enoent)

abbrev Naming (s : St) (o : OpenReplies) : Prop :=
  o.directory.rc ≤ 2147483647 ∧ proceed (s.regs R.mode) o.prior = true

abbrev Creating (s : St) (o : OpenReplies) : Prop := Naming s o ∧ o.random.rc = 16

abbrev Opened (s : St) (o : OpenReplies) : Prop := Creating s o ∧ o.create.rc ≤ 2147483647

def createTarget (o : OpenReplies) : Cursor :=
  if o.create.rc > 2147483647 then B.close_parent
  else if o.initial.regular then B.stage_fd else B.abort_stage

def target (s : St) (o : OpenReplies) : Cursor :=
  if o.directory.rc > 2147483647 then B.halt
  else if proceed (s.regs R.mode) o.prior then
    if o.random.rc ≠ 16 then B.close_parent else createTarget o
  else B.close_parent

def checkActions (o : OpenReplies) : List Action :=
  .meta .directory o.directory ::
    if o.directory.rc > 2147483647 then [] else statActions (.target o.directory.rc) o.prior

def nameActions (s : St) (r : Reply) : List Action :=
  .meta .random r :: if r.rc ≠ 16 then [] else
    [.unpack 55100 55000 16 1, .pack 53000 (src s) (56042 - src s + 1) 1 (stage s r ++ [0])]

def createActions (o : OpenReplies) : List Action :=
  .meta (.create o.directory.rc) o.create ::
    if o.create.rc > 2147483647 then [] else statActions (.descriptor o.create.rc) o.initial

def actions (s : St) (o : OpenReplies) : List Action :=
  checkActions o ++ if Naming s o then nameActions s o.random ++
    (if o.random.rc ≠ 16 then [] else createActions o) else []

/-- The part of RAM shared with clients, packed pathnames and data windows.
`50008` is included: publication does not report a missing *input*. -/
def Frame (s t : St) (es : List Event) : Prop :=
  ∀ {i}, (i < 9980 ∨ 9999 < i) → i ≠ 50007 → (i < 53000 ∨ 56042 < i) → Keeps s t es i

abbrev Retained (i : Fin 21) : Prop := i.val ≤ 5 ∨ i = R.count ∨ i = R.last

abbrev StageBytes (s : St) (r : Reply) (m : Mem) : Prop :=
  bytes m 53000 ((stage s r).length + 1) = stage s r ++ [0]

abbrev StageSite (e : Event) : Prop :=
  e.before 9980 = 257 ∧ e.before 9982 = 268859456 ∨ e.before 9980 = 5

/-- All continuations, including early errors. A successful `openat` has
not yet set `created = 1`: that happens only after a regular `fstat`. -/
structure Post (s : St) (o : OpenReplies) (t : St) (es : List Event) : Prop where
  reg : ∀ i, Retained i → t.regs i = s.regs i
  keeps : Frame s t es
  parent : t.regs R.parent = o.directory.rc
  error : t.mem 50007 = if Naming s o then 7 else 6
  prior : Naming s o → t.regs R.prior = if o.prior.regular then 1 else 0
  dev : Naming s o → o.prior.regular = true → t.regs R.dev = o.prior.fields.id.1
  ino : Naming s o → o.prior.regular = true → t.regs R.ino = o.prior.fields.id.2
  fd : Creating s o → t.regs R.fd = o.create.rc
  stage_mem : Creating s o → StageBytes s o.random t.mem
  stage_before : ∀ e ∈ es, e.command = 4 → StageSite e → StageBytes s o.random e.before
  created : Opened s o → t.regs R.created = 0
  stageDev : Opened s o → t.mem 54000 = o.initial.fields.id.1
  stageIno : Opened s o → t.mem 54001 = o.initial.fields.id.2

variable {s t u : St} {o : OpenReplies} {es fs : List Event} {i : Nat}

theorem Frame.trans (first : Frame s t es) (next : Frame t u fs) : Frame s u (es ++ fs) :=
  fun a b c => (first a b c).trans (next a b c)

theorem Post.frame (h : Post s o t es) (slots : i < 9980 ∨ 9999 < i) (diag : i ≠ 50007)
    (scratch : i < 53000 ∨ 56042 < i) : t.mem i = s.mem i := (h.keeps slots diag scratch).frame

theorem Post.before_frame (h : Post s o t es) {e : Event} (he : e ∈ es)
    (slots : i < 9980 ∨ 9999 < i) (diag : i ≠ 50007) (scratch : i < 53000 ∨ 56042 < i) :
    e.before i = s.mem i := (h.keeps slots diag scratch).before e he

theorem stage_length (s : St) (r : Reply) : (stage s r).length = 56042 - src s := by
  rw [stage, (HostPath.stageName_safe _ (bytes_length _ _ _)).1, src, basename]
  split <;> rfl

theorem src_bounds (s : St) : 56000 ≤ src s ∧ src s ≤ 56001 := by
  unfold src; split <;> decide

end FormLang.Stage2.HostedFile.Open
