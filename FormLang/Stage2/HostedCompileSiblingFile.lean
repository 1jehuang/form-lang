import FormLang.Stage2.HostedCompileSiblingFilePush

/-! One reached sibling read through the next request or resolver retry.
`ReadCall` scopes the existing Linux effects contract to this field. It
can be obtained from `Input.call` before looking up the sibling. Neither
a service reply nor a successful future resolver run is a premise. -/
namespace FormLang.Stage2.HostedCompile.SiblingFile
open ProofInbox (Path Directory Fits cursor sibling data limit ReadCall observations source)
open ProofInbox.Metadata (Inputs)
open ProofImports (File)
open ProofJobs (Cells)
open HostedFile (WriteReplies)
open SelfHost SelfHost.Stage1

/-- The single outer event and the entire nested execution share the same
before/after RAM. `frame` is relative to slot 23 before dispatch, including
the compiler's own status and terminator stores in the exceptions. -/
structure Served (s : St) (e : Inputs) (name : Cells) (dir : Path) (fs : List File)
    (world : Directory) (src : Cells) (regs : Fin 21 → Nat) (wr : WriteReplies)
    (t : St) (f : HostedFile.St) (es : List Event) : Prop
    extends Receipt s e name dir fs world src regs wr f es, Pushed s f.mem src t where
  compiler : Run B.before_202 s (if s.regs R.start < s.regs R.last then B.request else B.resolve)
    t [event s.mem f.mem]
  frame : ∀ i, HostedFile.Caller i → i ≠ 75 → (i < s.regs R.free ∨ t.regs R.free ≤ i) →
    t.mem i = s.mem i
  report : HostedFile.report t.mem = .success src.length
  fits : Fits (fs ++ [(name,src)])
  next : ProofInbox.readNext (observations e.env) dir (cursor fs) name =
    some (cursor (fs ++ [(name,src)]))

theorem mounted (s : St) (e : Inputs) (name : Cells) (dir : Path) (fs : List File)
    {world : Directory} {src : Cells} (h : Input s name dir fs)
    (call : ReadCall (observations e.env) e.path (sibling dir name)
      (data (cursor fs) name) (limit (cursor fs) name))
    (honest : e.Honest world)
    (fits : HostedFile.Ingress.Fits (e.packet (sibling dir name)) (limit (cursor fs) name))
    (got : source (observations e.env) (sibling dir name) (data (cursor fs) name)
      (limit (cursor fs) name) = some src) (regs : Fin 21 → Nat) (wr : WriteReplies) :
    ∃ t f es, Served s e name dir fs world src regs wr t f es := by
  obtain ⟨f,es,r⟩ := read h call honest fits got regs wr
  obtain ⟨t,push⟩ := r.push
  refine ⟨t,f,es,r,push,r.dispatch.thenSilent push.continuation,?_,?_,?_,?_⟩
  · intro i caller diag away
    rw [push.free] at away
    exact (push.kept i diag (by omega)).trans (r.readFrame i caller (by omega))
  · have low := h.low
    have keep (i : Nat) (status : 50005 ≤ i ∧ i ≤ 50008) : t.mem i = f.mem i :=
      push.kept i (by omega) (by omega)
    rw [← r.fileReport,HostedFile.report,HostedFile.report,keep 50005 (by decide),
      keep 50006 (by decide),keep 50007 (by decide),keep 50008 (by decide)]
  · apply h.fits.push_iff.mpr
    have bounds := r.bounds
    rw [h.free,h.left] at bounds
    exact bounds
  · simp [ProofInbox.readNext,h.guard,got,ProofInbox.push_cursor]

namespace Served
variable {s t : St} {e : Inputs} {name src : Cells} {dir : Path} {fs : List File}
  {world : Directory} {regs : Fin 21 → Nat} {wr : WriteReplies} {f : HostedFile.St} {es : List Event}
  (r : Served s e name dir fs world src regs wr t f es)
include r

theorem loaded : src = Artifact.codes (e.packet (sibling dir name)).body ∧
    world (sibling dir name) = some (e.packet (sibling dir name)).body :=
  (r.result.data r.outcome).2

theorem start : t.regs R.start = s.regs R.start :=
  r.regs _ (by decide) (by decide) (by decide) (by decide)

theorem last : t.regs R.last = s.regs R.last :=
  r.regs _ (by decide) (by decide) (by decide) (by decide)

theorem branch :
    (t.regs R.start < t.regs R.last ∧ Run B.before_202 s B.request t [event s.mem f.mem]) ∨
    (t.regs R.start = t.regs R.last ∧ Run B.before_202 s B.resolve t [event s.mem f.mem]) := by
  rw [r.start,r.last]
  have run := r.compiler
  split at run
  · exact .inl ⟨by assumption,run⟩
  · rename_i stop
    exact .inr ⟨Nat.le_antisymm r.input.order (Nat.le_of_not_lt stop),run⟩

theorem cursor_eq : t.regs R.free = (cursor (fs ++ [(name,src)])).free ∧
    t.regs R.left = (cursor (fs ++ [(name,src)])).left := by
  rw [← ProofInbox.push_cursor,r.free,r.left,r.input.free,r.input.left]
  exact ⟨rfl,rfl⟩

/-- Includes the entire serial arena, not just its consumed prefix. -/
theorem serial (i : Nat) (hi : 14000000 ≤ i) : t.mem i = s.mem i := by
  have room := r.toReceipt.bounds.2
  exact r.frame i (serialCaller hi) (by omega) (.inr (by rw [r.free]; omega))

theorem unread {xs : Cells} (lo : 17825792 ≤ s.regs R.start)
    (words : At s.mem (s.regs R.start) xs) : At t.mem (t.regs R.start) xs := by
  rw [r.start]
  exact At_frame words fun i first _ => r.serial i (by omega)

/-- In particular the spare word after the pushed record has not been
zeroed by either program. It retains whatever value the caller supplied. -/
theorem freeWord : t.mem (t.regs R.free) = s.mem (t.regs R.free) := by
  have lo := r.input.low
  have hi := r.toReceipt.bounds.2
  have free := r.free
  exact r.frame _ (HostedFile.caller (by omega) (by omega)) (by omega) (.inr (Nat.le_refl _))

/-- A caller that has placed the old records and the terminated name can
reuse all of them. There is no assumption about a second terminator. -/
theorem record (old : At s.mem 400000 ((cursor fs).image ++ name ++ [0])) :
    At t.mem 400000 (cursor (fs ++ [(name,src)])).image := by
  have len : 400000 + ((cursor fs).image ++ name ++ [0]).length = s.regs R.free := by
    rw [r.input.free,data,List.length_append,List.length_append,List.length_singleton]
    simp only [cursor,Nat.add_assoc]
  rw [← ProofInbox.push_cursor]
  change At t.mem 400000 (((cursor fs).image ++ name ++ [0]) ++ src ++ [0])
  rw [List.append_assoc _ src [0],At_append,len]
  refine ⟨At_frame old ?_,r.body⟩
  intro i lo hi
  have room := r.toReceipt.bounds.2
  exact r.frame i (HostedFile.caller (by omega) (by omega)) (by omega) (.inl (by omega))

end Served
end FormLang.Stage2.HostedCompile.SiblingFile
