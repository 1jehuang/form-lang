import FormLang.Stage2.HostedCompileGuardFailurePath

/-! From `resolve` to the first failed sibling guard. Only the earlier
fields of this batch use mounted reads. A too-long pathname, unlike a
failed length or budget check, adds a real slot-20 command, with no
nested file events. We preserve the argument frame across both kinds of
stop and do not retry the resolver. -/
namespace FormLang.Stage2.HostedCompile.Resolve
open ProofInbox (Directory Root cursor records observations ReadRounds suffix sibling)
open ProofInbox.Metadata (Inputs)
open ProofImports (File stems raw)
open ProofJobs (Cells)
open ProofGate.Ingress (Page)
open HostedFile (WriteReplies)
open Artifact (Bytes)

variable {seed : Bytes} {e : Inputs} {world : Directory} {r : Root} {s t : St}
  {files before prior todo more : List File} {name unused : Cells} {later : List Cells}
  {es tail : List Event}

/-- `Held` already separates the suffix literal from the first 4096
pathname words. Only a stem that passes the letter loop and produces a
longer path can require more. In that case the literal must stay clear
through the actual final NUL, not just through the scanner's window. -/
def GuardLiteralSafe (s : St) (r : Root) (name : Cells) : Prop :=
  name.length ≤ 250 → 4096 ≤ (sibling r.dir name).length →
    s.mem 1013 + suffix.length < 200000 ∨ 200000 + (sibling r.dir name).length < s.mem 1013

theorem GuardLiteralSafe.keep (safe : GuardLiteralSafe s r name) (args : Arguments s t) :
    GuardLiteralSafe t r name := by
  unfold GuardLiteralSafe
  rw [args 1013 (by unfold DriverWord; decide)]
  exact safe

namespace FailedGuard
variable (bad : FailedGuard e r files before name later)
  (rounds : ReadRounds (observations e.env) e.path r files)
include bad rounds

/-- The body and later fields need not be readable. The name is a real
identifier, both arena checks are discharged by source accounting, and
all tests are executed in the priority of the fetched compiler. -/
theorem stopRequest (h : Queue s e.path r (files ++ before) ((name,unused) :: more))
    (safe : GuardLiteralSafe s r name) :
    ∃ t tail, Run B.request s B.halt t tail ∧ Arguments s t ∧
      GuardExit r name (cursor (files ++ before)).free (cursor (files ++ before)).left t tail := by
  have room := bad.room rounds
  by_cases long : 250 < name.length
  · obtain ⟨t,path,args,diag⟩ := GuardFailure.letters h bad.identifier room long
    exact ⟨t,[],path,args,.letters long diag⟩
  have size := Nat.le_of_not_gt long
  have apart : s.mem 1013 + suffix.length < 200000 ∨
      200000 + r.dir.length + name.length + suffix.length < s.mem 1013 := by
    have len : (sibling r.dir name).length = r.dir.length + name.length + suffix.length := by
      rw [sibling,List.length_append,List.length_append,List.length_map,Nat.add_assoc]
    have := h.literalApart.path
    by_cases over : 4096 ≤ (sibling r.dir name).length
    · have := safe size over; omega
    · omega
  obtain ⟨path,args⟩ := GuardFailure.appendName h bad.identifier room size apart
  by_cases empty : (cursor (files ++ before)).left = 0
  · have stop := GuardFailure.exhausted (s := SiblingName.suffixed s r (files ++ before) name)
      (h.left.trans empty)
    exact ⟨_,[],path.thenSilent stop.1,args.trans stop.2,.exhausted size empty rfl⟩
  have over := ((bad.causes rounds).resolve_left long).resolve_left empty
  obtain ⟨t,ev,finish,frame,exit⟩ := GuardFailure.pathname h.toHeld bad.identifier size room empty over
  exact ⟨t,[ev],path.silentThen finish,args.trans frame,exit⟩

/-- Earlier fields have genuine successful sites. The queue index after
those fields has no interpretation as a list of successful reads. -/
theorem stop (page : Page) (wr : WriteReplies) (mount : Mounted e world)
    (split : before = prior ++ todo)
    (h : Queue s e.path r (files ++ prior) (todo ++ (name,unused) :: more))
    (safe : GuardLiteralSafe s r name) :
    ∃ t es tail, Run B.request s B.halt t (es ++ tail) ∧
      Schedule seed e world (filesAt r.dir todo) es ∧ Arguments s t ∧
      GuardExit r name (cursor (files ++ before)).free (cursor (files ++ before)).left t tail ∧
      es.map HostPort.Event.command = List.replicate todo.length 20 := by
  induction todo generalizing prior s with
  | nil =>
    rw [List.append_nil] at split
    subst prior
    obtain ⟨t,tail,path,args,exit⟩ := bad.stopRequest rounds h safe
    exact ⟨t,[],tail,path,.nil,args,exit,rfl⟩
  | cons f rest ih =>
    obtain ⟨a,src⟩ := f
    obtain ⟨u,ev,path,read,next,args⟩ := advance (more := rest ++ (name,unused) :: more)
      page wr mount (bad.earlier rounds split) h
    have resumeAt : resume (rest ++ (name,unused) :: more) = B.request := by cases rest <;> rfl
    rw [resumeAt] at path
    rw [List.append_assoc] at next
    obtain ⟨t,es,tail,finish,calls,frame,exit,commands⟩ := ih (prior := prior ++ [(a,src)])
      (by rw [List.append_assoc,List.singleton_append,← split]) next (safe.keep args)
    refine ⟨t,ev::es,tail,path.trans finish,.file read calls,args.trans frame,exit,?_⟩
    rw [List.map_cons,read.command,commands,List.length_cons,List.replicate_succ]

end FailedGuard

structure GuardStopped (seed : Bytes) (e : Inputs) (world : Directory) (r : Root)
    (before : List File) (name : Cells) (s t : St) (es tail : List Event) : Prop where
  path : Run B.resolve s B.halt t (es ++ tail)
  calls : Schedule seed e world (filesAt r.dir before) es
  commands : es.map HostPort.Event.command = [1,9] ++ List.replicate before.length 20
  args : Arguments s t
  reason : GuardExit r name (s.regs R.free + (records before).length)
    (s.regs R.left - raw before) t tail

namespace GuardStopped
variable (h : GuardStopped seed e world r before name s t es tail)
include h

theorem last : tail = [] ∨ ∃ ev, tail = [ev] ∧ LongRead ev := h.reason.last

theorem diagnostic : t.mem 75 =
    if 250 < name.length then 26 else if s.regs R.left - raw before = 0 then 22 else 27 :=
  h.reason.diagnostic

theorem status : t.mem 75 = 22 ∨ t.mem 75 = 26 ∨ t.mem 75 = 27 := by
  rw [h.diagnostic]
  split
  · simp
  · split <;> simp

theorem nonzero : t.mem 75 ≠ 0 := by have := h.status; omega

end GuardStopped

/-- Exact placement version. For an overlong *name*, or an in-window
pathname with no remaining budget, `safe` holds without any additional
restriction on the original `Held` state. -/
theorem failGuardAt (ok : LinuxSeed.verify seed = true) (page : Page) (wr : WriteReplies)
    (mount : Mounted e world) (rounds : ReadRounds (observations e.env) e.path r files)
    (bad : FailedGuard e r files before name later) (h : Held s e.path r files)
    (safe : GuardLiteralSafe s r name) :
    ∃ t es tail, GuardStopped seed e world r before name s t es tail := by
  obtain ⟨u,es,call⟩ := attempt ok h (ProofImports.run_batch bad.asked).1
  let rest : List File := later.map (fun a => (a,[]))
  let pending : List File := before ++ (name,[]) :: rest
  have names : stems pending = stems before ++ name :: later := by
    simp [pending,rest,stems,Function.comp_def]
  obtain ⟨ask,queue⟩ := call.askWire (more := pending) (by rw [names]; exact bad.asked)
  have start : Queue (asking u) e.path r (files ++ []) pending := by
    rw [List.append_nil]; exact queue
  obtain ⟨t,reads,tail,path,calls,args,exit,commands⟩ := bad.stop (seed := seed) (prior := [])
    (todo := before) (unused := []) (more := rest) rounds page wr mount rfl start (safe.keep call.args)
  refine ⟨t,es ++ reads,tail,?_,.prepend call.localCalls calls,?_,call.args.trans args,?_⟩
  · rw [List.append_assoc]; exact ask.trans path
  · rw [List.map_append,call.commands,commands]
  · rw [h.free,h.left]
    simpa only [cursor,records,List.flatMap_append,List.length_append,ProofInbox.raw_append,
      Nat.sub_sub,Nat.add_assoc] using exit

/-- A uniform sufficient literal window for all reachable batches. The
extra 250 cells cover the largest possible sibling stem even in the
longest valid root directory. No filesystem packet is assumed for the
rejected field, including the case where slot 20 is invoked. -/
theorem failGuard (ok : LinuxSeed.verify seed = true) (page : Page) (wr : WriteReplies)
    (mount : Mounted e world) (rounds : ReadRounds (observations e.env) e.path r files)
    (bad : FailedGuard e r files before name later) (h : Held s e.path r files)
    (apart : s.mem 1013 + suffix.length < 200000 ∨ 204346 ≤ s.mem 1013) :
    ∃ t es tail, GuardStopped seed e world r before name s t es tail := by
  apply failGuardAt ok page wr mount rounds bad h
  intro size _
  have := GuardFailure.span h.valid size
  rw [sibling,List.length_append,List.length_append,List.length_map]; omega

end FormLang.Stage2.HostedCompile.Resolve
