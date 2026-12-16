import FormLang.Stage2.ProofUnpackWindow

/-! From raw descriptor and mapping contracts to every and only payload
unpack in the hosted closure. The input file for `LinuxSeed.verify` is the
same at each command. The checks do not require successful resolution,
lookup, read or close. The caller cuts are those of `ProofReadCommand` and
`ProofUnpackCommand`. This does not execute the resolver's control program
or claim that the separate commands share an unchanged physical layout. -/
namespace FormLang.Stage2.ProofInbox.ReadEnv
open ProofImports ProofJobs
open Artifact (codes)
open LinuxPack (ramWords)

/-- A single witness ties command 4, its saved guards, command 6 and its
measured result to the resolver's accepted cells at this exact site. -/
def MappedTransport (file : Artifact.Bytes) (env : ReadEnv) (world : Directory)
    (path q : Path) (d m : Nat) (src : Cells) : Prop :=
  ∃ p g u y z, UnpackCall env path q d m p ∧ p.Unpacked file d m g u y z ∧
    world q = some p.contents ∧ ramWords g.layout z d p.size = src ∧
    source (observations env) q d m = some src

structure UnpackedClosure (file : Artifact.Bytes) (env : ReadEnv) (world : Directory)
    (path : Path) (files : List File) (r : Root) : Prop extends Closure env world path files r where
  position : ∀ prior f later, files = prior ++ f :: later →
    let site := readSite prior f.1
    MappedTransport file env world path (sibling r.dir f.1) site.1 site.2 f.2

variable {file : Artifact.Bytes} {env : ReadEnv} {world : Directory} {path q : Path}
  {p : ReadPort} {d m : Nat} {src : Cells} {files : List File} {r : Root}

private theorem Transport.unpack (t : Transport env world q d m src)
    (seed : LinuxSeed.verify file = true) (maps : Mappings env path)
    (call : ReadCall (observations env) path q d m)
    (seen : Observed (observations env) q src) (size : src.length ≤ m) :
    MappedTransport file env world path q d m src := by
  obtain ⟨p,u,y,opened,ran,got,_,_,entry,bytes⟩ := t
  have pos := seen.valid.1
  rw [bytes,codes,List.length_map,ran.regular.stable] at pos
  have ok := ran.accepts.mpr (ran.exact.mp (by rw [got]; rfl))
  have issue := (unpackCall_iff call opened ran).mpr ⟨ok,Nat.ne_of_gt pos⟩
  obtain ⟨g,access⟩ := maps issue
  obtain ⟨z,unpacked⟩ := ran.unpack seed ok issue.nonempty access
  obtain ⟨lo,hi,room,cap⟩ := call.bounds
  exact ⟨p,g,u,y,z,issue,unpacked,entry,Option.some.inj (unpacked.result.symm.trans got),
    (source_iff lo hi room cap).mpr ⟨seen,size⟩⟩

/-- Use the read and close states from the original closure transport.
Nonemptiness follows from resolution, not from an OS precondition. -/
theorem Closure.unpack (c : Closure env world path files r) (seed : LinuxSeed.verify file = true)
    (maps : Mappings env path) (loaded : load (observations env) path = some files) :
    UnpackedClosure file env world path files r := by
  refine ⟨c,?_⟩
  intro prior f later pos
  obtain ⟨call,seen,size⟩ := read_position loaded c.valid pos
  exact (c.transport prior f later pos).unpack seed maps call seen size

/-- The root uses the supplied raw pathname, not a synthesized alternate
name, and the initial fixed destination even when there are no siblings. -/
theorem UnpackedClosure.root_at (c : UnpackedClosure file env world path files r) :
    ∃ src more, files = (codes r.stem,src) :: more ∧
      MappedTransport file env world path path 3500000 131072 src := by
  obtain ⟨src,more,eq⟩ := c.root
  refine ⟨src,more,eq,?_⟩
  have got := c.position [] (codes r.stem,src) more eq
  simpa only [c.valid.path_eq,readSite,ite_true] using got

/-- No extra payload commands, not even at a different cursor or limit
for a path in the closure. The inherited `distinct` rules out duplicates. -/
theorem UnpackedClosure.issued (c : UnpackedClosure file env world path files r) (q d m) :
    (∃ p, UnpackCall env path q d m p) ↔
      ∃ prior f later, files = prior ++ f :: later ∧ q = sibling r.dir f.1 ∧
        (d,m) = readSite prior f.1 := by
  constructor
  · rintro ⟨_,issue⟩; exact (c.called q d m).mp issue.call
  rintro ⟨prior,f,later,pos,rfl,site⟩
  have t := c.position prior f later pos
  dsimp only at t
  rw [← site] at t
  obtain ⟨p,_,_,_,_,call,_⟩ := t
  exact ⟨p,call⟩

/-- The structural characterization is independent of the executable
outcome: all reachable directory paths must have full raw returns. -/
def Ready (env : ReadEnv) (world : Directory) (path : Path) : Prop :=
  ∀ s, Root.Valid path s → ∀ name, Reachable world s name → Available env (sibling s.dir name)

/-- `reached` also covers commands before a later failure, including a
file that fails the NUL check on the just-unpacked cells. `outcome` needs
no successful load or supplied file list, ideal or actual. -/
structure UnpackExact (file : Artifact.Bytes) (env : ReadEnv) (world : Directory) (path : Path) : Prop where
  honest : Honest env world path
  reached : ∀ ⦃q d m p⦄, UnpackCall env path q d m p →
    ∃ g u y z, p.Unpacked file d m g u y z ∧ world q = some p.contents ∧
      let xs := ramWords g.layout z d p.size
      source (observations env) q d m = if 0 ∈ xs then none else some xs
  outcome : (load (observations env) path = none ∧
      (load (regular world) path = none ∨ ¬ Ready env world path)) ∨
    ∃ files r, load (observations env) path = some files ∧
      load (regular world) path = some files ∧ UnpackedClosure file env world path files r

/-- The aggregate API. Raw environment hits need not be available, and
mappings are required only where the payload command is actually issued. -/
theorem unpack_exact (seed : LinuxSeed.verify file = true) (h : Honest env world path)
    (maps : Mappings env path) : UnpackExact file env world path := by
  refine ⟨h,?_,?_⟩
  · intro q d m p issue
    obtain ⟨u,y,ran,eq⟩ := h.command issue.call issue.opened issue.within
    obtain ⟨ok,nz⟩ := (unpackCall_iff issue.call issue.opened ran).mp issue
    obtain ⟨g,access⟩ := maps issue
    obtain ⟨z,unpacked⟩ := ran.unpack seed ok nz access
    refine ⟨g,u,y,z,unpacked,(h.opened issue.opened).1,?_⟩
    have ne : ramWords g.layout z d p.size ≠ [] :=
      List.ne_nil_of_length_pos (by rw [LinuxPack.ramWords_length]; exact Nat.pos_of_ne_zero nz)
    simp only [eq,unpacked.result,Option.bind_some,ne,false_or]
  cases actual : load (observations env) path with
  | none =>
    refine .inl ⟨rfl,?_⟩
    cases ideal : load (regular world) path with
    | none => exact .inl rfl
    | some files =>
      refine .inr fun available => ?_
      cases actual.symm.trans (load_of_available h ideal available)
  | some files =>
    obtain ⟨ideal,r,c⟩ := (load_exact h).mp actual
    exact .inr ⟨files,r,rfl,ideal,c.unpack seed maps actual⟩

/-- The forward projection for an existing hosted launch. -/
theorem UnpackExact.closure (a : UnpackExact file env world path)
    (loaded : load (observations env) path = some files) :
    ∃ r, UnpackedClosure file env world path files r := by
  rcases a.outcome with ⟨no,_⟩ | ⟨_,r,yes,_,c⟩
  · cases no.symm.trans loaded
  cases Option.some.inj (yes.symm.trans loaded)
  exact ⟨r,c⟩

/-- Equivalently, construct the actual load and all physical witnesses
from just the ideal resolver and the availability of raw kernel returns. -/
theorem UnpackExact.load_iff (a : UnpackExact file env world path) :
    (load (observations env) path = some files ∧ ∃ r, UnpackedClosure file env world path files r) ↔
    load (regular world) path = some files ∧ Ready env world path := by
  refine ⟨fun h => (load_available a.honest).mp h.1,fun h => ?_⟩
  have loaded := (load_available a.honest).mpr h
  exact ⟨loaded,a.closure loaded⟩

/-- Missing lookup/open or any unavailable reached descriptor precludes
both a successful load and an unpack at that call. -/
theorem UnpackExact.reject (a : UnpackExact file env world path)
    (call : ReadCall (observations env) path q d m) (bad : ¬ Available env q) :
    load (observations env) path = none ∧ ¬ ∃ p, UnpackCall env path q d m p := by
  refine ⟨ReadEnv.reject a.honest call bad,?_⟩
  rintro ⟨p,issue⟩
  obtain ⟨_,_,_,_,run,_⟩ := a.reached issue
  exact bad ⟨p,issue.opened,run.read.accepts.mp run.guards⟩

theorem UnpackExact.reject_return (a : UnpackExact file env world path)
    (call : ReadCall (observations env) path q d m) (opened : env q = some p)
    (bad : p.err ≠ none ∨ p.r.x.r 0 < p.size ∨ p.c.x.r 0 ≠ 0) :
    load (observations env) path = none ∧ ¬ UnpackCall env path q d m p ∧
    (p.size ≤ m → ∃ u y, p.Execution d m u y ∧ p.result u y = none ∧
      source (observations env) q d m = none) := by
  obtain ⟨no,failed⟩ := ReadEnv.reject_return a.honest call opened bad
  refine ⟨no,fun issue => ?_,failed⟩
  obtain ⟨_,_,_,_,run,_⟩ := a.reached issue
  cases (run.read.reject bad).symm.trans run.result

/-- Even if read and close pass, an empty descriptor yields no payload
command and is rejected by the resolver's separate nonempty check. -/
theorem UnpackExact.empty (a : UnpackExact file env world path)
    (call : ReadCall (observations env) path q d m) (opened : env q = some p) (zero : p.size = 0) :
    load (observations env) path = none ∧ ¬ UnpackCall env path q d m p ∧
    source (observations env) q d m = none ∧ ∃ u y, p.Execution d m u y ∧
      p.result u y = if p.r.x.r 0 = p.size ∧ p.c.x.r 0 = 0 then some [] else none := by
  obtain ⟨u,y,ran,eq⟩ := a.honest.command call opened (by omega)
  refine ⟨?_,fun issue => issue.nonempty zero,?_,u,y,ran,ran.empty zero⟩
  · apply Option.eq_none_iff_forall_ne_some.mpr
    intro files loaded
    obtain ⟨_,c⟩ := a.closure loaded
    obtain ⟨_,issue⟩ := (c.issued q d m).mpr ((c.called q d m).mp call)
    cases Option.some.inj (issue.opened.symm.trans opened)
    exact issue.nonempty zero
  · rw [eq,ran.empty zero]
    split <;> simp

end FormLang.Stage2.ProofInbox.ReadEnv
