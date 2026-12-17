import FormLang.Stage2.HostedCompileEntry
import FormLang.Stage2.HostedFileIngressResult

/-! A real slot 20 execution under the first compiler event. The compiler
resumes with the *entire* returned file RAM. The file-service packets are
independent of the caller and need not make the read succeed. Interpreting
them as a particular directory uses the separate ingress hypotheses below. -/
namespace FormLang.Stage2.HostedCompile.Entry
open ProofInbox (Path Root)
open HostedFile (ReadReplies WriteReplies)

/-- The before/after pair of the only compiler event is exactly the input
and output of this invocation of `files.form`. File registers need not
agree with the compiler registers. -/
structure Served (s : St) (path : Path) (r : Root) (regs : Fin 21 → Nat)
    (rd : ReadReplies) (wr : WriteReplies) (t : HostedFile.St) (es : List Event) : Prop where
  compiler : Run B.entry s B.after_80 (resume s path r t.mem) [event s.mem t.mem]
  request : Request s.mem path (before s.mem)
  registers : Registers s.mem path r (resume s path r t.mem)
  file : HostedFile.Run HostedFile.B.entry ⟨regs,before s.mem⟩ HostedFile.B.halt t es
  post : HostedFile.Post (before s.mem) rd wr t es

variable {path : Path} {r : Root}

theorem serve_root (s : St) (h : Input s.mem path r) (regs : Fin 21 → Nat)
    (rd : ReadReplies) (wr : WriteReplies) : ∃ t es, Served s path r regs rd wr t es := by
  have req := request h
  obtain ⟨t,es,file,post⟩ := HostedFile.input_run ⟨regs,before s.mem⟩ rd wr req.accepted req.reading
  exact ⟨t,es,first s h t.mem,req,registers s h t.mem,file,post⟩

namespace Served
variable {s : St} {regs : Fin 21 → Nat} {rd : ReadReplies} {wr : WriteReplies}
  {t : HostedFile.St} {es : List Event} (run : Served s path r regs rd wr t es)
include run

theorem status : HostedFile.report t.mem = HostedFile.readReport (before s.mem) rd := by
  rw [run.post.status,HostedFile.result,run.request.accepted]
  exact ite_eq_left run.request.reading

theorem pass : t.mem 50005 = 1 ↔ HostedFile.Read.ok (HostedFile.input (before s.mem)) rd = true :=
  run.post.read_pass run.request.accepted run.request.reading

theorem actual : t.mem 50006 =
    if HostedFile.Read.ok (HostedFile.input (before s.mem)) rd then rd.entry.fields.size else 0 :=
  congrArg HostedFile.Report.actual run.status

theorem size : t.mem 50006 ≤ 131072 := by
  rw [run.actual]
  split
  · rename_i ok
    exact (HostedFile.Read.ok_iff.mp ok).2.1
  · decide

theorem count (ok : t.mem 50005 = 1) :
    t.mem 50006 = HostedFile.Read.count (HostedFile.input (before s.mem)) rd := by
  have hit := run.pass.mp ok
  have eq := (HostedFile.Read.bounds (HostedFile.Read.ok_accepted hit)).2.2.2.2
  change rd.entry.fields.size = 1 * HostedFile.Read.count (HostedFile.input (before s.mem)) rd at eq
  rw [run.actual,ite_eq_left hit,eq,Nat.one_mul]

/-- Only the returned span may have changed among the caller words. In
particular a failed call preserves *all* of them, even in the data arena. -/
theorem frame (i : Nat) (caller : HostedFile.Caller i)
    (away : i < 3500000 ∨ 3500000 + t.mem 50006 ≤ i) : t.mem i = before s.mem i := by
  apply run.post.frame i caller
  by_cases ok : t.mem 50005 = 1
  · rw [run.count ok] at away
    exact .inr (.inr away)
  · exact .inr (.inl ok)

theorem flags : Flags t.mem 97 := by
  have same (i : Nat) (atFlag : i ≤ 77 ∨ (12010 ≤ i ∧ i ≤ 12014) ∨ i = 8500000) :
      t.mem i = before s.mem i := by
    have := run.size
    exact run.frame i ⟨by omega,by omega,by omega,by omega,by omega⟩ (by omega)
  constructor <;> exact (same _ (by decide)).trans rfl

/-- The pathname itself may overlap the destination. Require separation
from the actual returned bytes only when reusing that name after the read. -/
theorem path_words (away : s.mem 70 + path.length < 3500000 ∨ 3500000 + t.mem 50006 ≤ s.mem 70) :
    HostPath.Through t.mem (s.mem 70) path := by
  have valid := (HostPath.request_exact.mp run.request.accepted).2
  have raw := (HostPath.parts_exact.mp (rfl : HostPath.parts path = HostPath.parts path)).1
  obtain ⟨words,⟨lo,_,hi⟩,_,_⟩ := valid
  rw [run.request.pathPtr,raw] at words hi
  rw [run.request.pathPtr] at lo
  obtain ⟨clean,cells⟩ := HostPath.through_exact.mp words
  refine HostPath.through_exact.mpr ⟨clean,(HostedFile.cells_eq ?_).trans cells⟩
  intro i lt
  exact run.frame _ (HostedFile.caller (by omega) (by omega)) (by omega)

end Served

/-- At the root `ReadCall` is derived from the validated source name alone.
No lookup, open, descriptor check, payload or close success is assumed. -/
theorem mounted {e : ProofInbox.Metadata.Inputs} {world : ProofInbox.Directory}
    (s : St) (h : Input s.mem e.path r) (g : ProofGate.Ingress.Page)
    (root : g.root = s.mem 70) (follow : e.followRoot = (s.mem 79 == 0))
    (honest : e.Honest world) (fits : HostedFile.Ingress.Fits (e.packet e.path) 131072)
    (regs : Fin 21 → Nat) (wr : WriteReplies) :
    ∃ t es, Served s e.path r regs (HostedFile.Ingress.canonical (e.packet e.path)) wr t es ∧
      HostedFile.Ingress.Result e world e.path 3500000 131072 t.mem := by
  have call : ProofInbox.ReadCall (ProofInbox.observations e.env) e.path e.path 3500000 131072 :=
    .root h.valid
  obtain ⟨t,es,run⟩ := serve_root s h regs (HostedFile.Ingress.canonical (e.packet e.path)) wr
  exact ⟨t,es,run,(fits.packets call honest).result call honest (ingress g h root follow) run.post⟩

end FormLang.Stage2.HostedCompile.Entry
