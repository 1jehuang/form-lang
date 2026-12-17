import FormLang.Stage2.HostedCompileJobsSpec
import FormLang.Stage2.HostedCompileCandidateLayout
import FormLang.Stage2.ProofPortStage

/-!
# The proof request in place, at the actual command-21 store

The root and jobs originated at the module split. The final ISA and the
one ELF were copied from the compiler or its SIMD overlay. Together these
spans already form the full driver request: take the current RAM as the
dirty base and show every installation step is the identity. In particular
there is no second host copy of the image, and the ELF header is not part
of the quoted payload.
-/
namespace FormLang.Stage2.HostedCompile
open SelfHost SelfHost.Stage1
open ProofGate (Files From Prepared)
open ProofSource (Plan)
open ProofDriver (RAM wire read write)
open TermQuote (Snapshot)

variable {p : Plan} {m h : RAM} {s t u : St} {files : Files}

structure Pending (p : Plan) (m : RAM) : Prop where
  program : At m 800000 p.source.program
  jobs : At m 1000000 (wire p.emit.jobs)
  start : m 12000 = 1000000
  stop : m 12001 = 1000000 + (wire p.emit.jobs).length
  count : m 12004 = p.n
  mode : m 12012 = 524288
  len : m 12013 = p.source.program.length

theorem Jobs.Copied.pending (c : Jobs.Copied p s t) (mode : s.mem 12012 = 524288) :
    Pending p t.mem :=
  ⟨c.program,c.jobs,c.start,c.endJob,c.count,
    (c.low (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans mode,c.length⟩

theorem wire_bound (src : From true files p) : (wire p.emit.jobs).length ≤ 1048576 := by
  have total := (Jobs.bounds src).total
  rw [Jobs.size] at total
  omega

theorem Pending.keep (a : Pending p m) (src : From true files p)
    (frame : ∀ i, 12000 ≤ i → i < 2100000 → h i = m i) : Pending p h := by
  have size := (Jobs.bounds src).program
  have total := wire_bound src
  refine ⟨At_frame a.program (fun i lo hi => frame _ (by omega) (by omega)),
    At_frame a.jobs (fun i lo hi => frame _ (by omega) (by omega)),?_,?_,?_,?_,?_⟩
  all_goals rw [frame _ (by decide) (by decide)]
  · exact a.start
  · exact a.stop
  · exact a.count
  · exact a.mode
  exact a.len

theorem Candidate.Layout.pending (c : Candidate.Layout s h) (src : From true files p)
    (before : Pending p s.mem) : Pending p h := by
  obtain ⟨start,stop,count,mode,len,_⟩ := c.controls
  exact ⟨c.root before.program (Jobs.bounds src).program,c.jobs before.jobs (wire_bound src),
    start.trans before.start,stop.trans before.stop,count.trans before.count,mode.trans before.mode,
    len.trans before.len⟩

private theorem put_same {a : Nat} {xs : List Nat} (present : At h a xs) : write h a xs = h := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨head,tail⟩ := At_cons.mp present
    have same : Isa.upd h a x = h := by
      funext i
      rw [Isa.upd]; split
      · subst i; exact head.symm
      rfl
    rw [write,same]; exact ih tail

def packet (p : Plan) (s : St) : Snapshot := ⟨Candidate.image s,p.source.program,Candidate.payload s⟩

theorem Candidate.Layout.prepared (c : Candidate.Layout s h) (ok : Candidate.Valid s)
    (bound : s.regs R.w ≤ 524288) (src : From true files p) (before : Pending p s.mem) :
    Prepared p (packet p s) h h := by
  have data := c.pending src before
  have image : (Candidate.image s).length ≤ 524288 := by rw [Candidate.image,ProofDriver.read_length]; exact bound
  have rootEq : (packet p s).source = p.source.program := rfl
  have mlen : (packet p s).image.length ≤ 524288 := by simpa only [packet] using image
  have plen : (packet p s).payload.length ≤ 241664 := by simpa only [packet] using ok.payloadSize.2
  obtain ⟨g,prep⟩ := src.prepare rootEq mlen plen h
  have first : At h 12000 [1000000,1000000+(wire p.emit.jobs).length,2100000,
      (Candidate.image s).length,p.n] := by
    simp only [At_cons]
    exact ⟨data.start,data.stop,c.pointer,c.words,data.count,At_nil _ _⟩
  have second : At h 12012 [524288,p.emit.program.length,(Candidate.payload s).length] := by
    simp only [At_cons]
    exact ⟨data.mode,data.len,c.quoted,At_nil _ _⟩
  have root : At h 800000 p.emit.program := data.program
  have eq := ProofGate.Port.installed prep
  simp only [packet,ProofDriver.install,put_same first,put_same second,put_same root,put_same data.jobs,
    put_same c.isa,put_same (c.body ok)] at eq
  exact eq ▸ prep

end FormLang.Stage2.HostedCompile
