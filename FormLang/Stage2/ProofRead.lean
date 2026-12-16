import FormLang.Stage2.ProofReadCommand
import FormLang.Stage2.ProofReadPosition

/-! Join the hosted import loop to the returning Linux command-4 sites.
The stable directory need not be fully openable. Unrelated entries and
fields after a failure require no command run or bounds. Neither the OS
contract nor the raw observation adapter asks for a successful guard. -/
namespace FormLang.Stage2.ProofInbox.ReadEnv
open Artifact (codes)
open ProofImports ProofJobs

/-- An environment hit is a stable regular descriptor for this raw path,
read from offset zero. Only after the path is requested and the size fits
must the command entry and kernel replies satisfy the private RAM contract.
File identities can alias, and snapshots can change between commands. -/
structure Honest (env : ReadEnv) (world : Directory) (path : Path) : Prop where
  opened : ∀ ⦃q p⦄, env q = some p → world q = some p.contents ∧ p.Regular
  replies : ∀ ⦃q d m p⦄, ReadCall (observations env) path q d m → env q = some p →
    p.size ≤ m → p.OS

/-- Availability only tests the existence of the descriptor and the raw
return registers. It does not mention the resolver, guard or payload. -/
def Available (env : ReadEnv) (q : Path) : Prop := ∃ p, env q = some p ∧ p.success

/-- The same bytes at all four boundaries: directory, descriptor, actual
post-close private window, and the width-one cells passed to the resolver. -/
def Transport (env : ReadEnv) (world : Directory) (q : Path) (d m : Nat) (src : Cells) : Prop :=
  ∃ p u z, env q = some p ∧ p.Execution d m u z ∧ p.result u z = some src ∧
    HostPacking.pack 1 src = some p.contents ∧ p.payload z = p.contents ∧
    world q = some p.contents ∧ src = codes p.contents

/-- Exactly the positions actually read, indexed in resolution order.
`readSite []` is (3500000,131072); every other `readSite prior` uses the
current `data (cursor prior)` and `limit (cursor prior)`. -/
structure Closure (env : ReadEnv) (world : Directory) (path : Path) (files : List File)
    (r : Root) : Prop where
  valid : r.Valid path
  root : ∃ src more, files = (codes r.stem,src) :: more
  reachable : ∀ name, Reachable world r name ↔ name ∈ stems files
  distinct : ((stems files).map (sibling r.dir)).Nodup
  called : ∀ q d m, ReadCall (observations env) path q d m ↔
    ∃ prior f later, files = prior ++ f :: later ∧ q = sibling r.dir f.1 ∧
      (d,m) = readSite prior f.1
  transport : ∀ prior f later, files = prior ++ f :: later →
    let site := readSite prior f.1
    Transport env world (sibling r.dir f.1) site.1 site.2 f.2

variable {env : ReadEnv} {world : Directory} {path q : Path} {r : Root} {files : List File}
  {p : ReadPort} {d m : Nat} {src : Cells}

private theorem hit {o} (found : observations env q = some o) :
    ∃ p, env q = some p ∧ o = p.read := by
  obtain ⟨p,opened,report⟩ := Option.bind_eq_some_iff.mp found
  unfold ReadPort.report at report
  split at report <;> try contradiction
  exact ⟨p,opened,(Option.some.inj report).symm⟩

theorem Honest.stable (h : Honest env world path) : Stable (observations env) world := by
  intro q o found _
  obtain ⟨p,opened,rfl⟩ := hit found
  exact (h.opened opened).1

/-- A real pair of executions also on failure. Only the ordinary nonempty
and NUL checks remain after the guarded, post-close caller cells. -/
theorem Honest.command (h : Honest env world path) (call : ReadCall (observations env) path q d m)
    (opened : env q = some p) (within : p.size ≤ m) :
    ∃ u z, p.Execution d m u z ∧ source (observations env) q d m =
      (p.result u z).bind fun xs => if xs = [] ∨ 0 ∈ xs then none else some xs := by
  obtain ⟨low,high,space,cap⟩ := call.bounds
  obtain ⟨u,z,ran⟩ := ReadPort.run (h.opened opened).2 (h.replies call opened within)
    within low high space cap
  refine ⟨u,z,ran,?_⟩
  rw [source,observations,opened,Option.bind_some,ran.refines,Option.bind_assoc]
  rfl

private theorem deliver (h : Honest env world path) (call : ReadCall (observations env) path q d m)
    (seen : Observed (observations env) q src) (size : src.length ≤ m) :
    Transport env world q d m src := by
  obtain ⟨low,high,space,cap⟩ := call.bounds
  have got := (source_iff low high space cap).mpr ⟨seen,size⟩
  obtain ⟨o,found,full⟩ := seen
  obtain ⟨p,opened,rfl⟩ := hit found
  have len : src.length = p.size := by
    rw [full.bytes,codes,List.length_map,full.stable]; rfl
  obtain ⟨u,z,ran,eq⟩ := h.command call opened (by omega)
  rw [eq] at got
  obtain ⟨xs,result,good⟩ := Option.bind_eq_some_iff.mp got
  split at good <;> try contradiction
  cases good
  obtain ⟨_,packed,ram⟩ := ran.delivered result
  exact ⟨p,u,z,opened,ran,result,packed,ram,(h.opened opened).1,full.bytes⟩

theorem Transport.available (t : Transport env world q d m src) : Available env q := by
  obtain ⟨p,u,z,opened,ran,got,_⟩ := t
  exact ⟨p,opened,ran.exact.mp (by rw [got]; rfl)⟩

/-- Forward direction, for composition with an existing hosted launch.
In particular the hypothetical directory resolution is *not* an input. -/
theorem closure (h : Honest env world path) (ok : load (observations env) path = some files) :
    ∃ r, Closure env world path files r := by
  obtain ⟨r,valid,reach,_⟩ := load_world h.stable ok
  obtain ⟨_,src,more,first,eq,_⟩ := load_observed ok
  cases Option.some.inj ((rootName_iff.mpr valid).symm.trans (rootName_iff.mpr first.valid))
  refine ⟨r,valid,⟨src,more,eq⟩,reach,load_distinct ok r.dir,
    fun _ _ _ => ReadCall.iff_position ok valid,?_⟩
  intro prior f later pos
  obtain ⟨call,seen,size⟩ := read_position ok valid pos
  exact deliver h call seen size

/-- Conversely, any reached call in the successful run has a matching
execution at exactly those parameters, including the root via `.root`. -/
theorem Closure.at_call (c : Closure env world path files r)
    (call : ReadCall (observations env) path q d m) : ∃ src, Transport env world q d m src := by
  obtain ⟨prior,f,later,pos,rfl,site⟩ := (c.called q d m).mp call
  have t := c.transport prior f later pos
  dsimp only at t
  rw [← site] at t
  exact ⟨f.2,t⟩

theorem Closure.available (c : Closure env world path files r) :
    ∀ s, Root.Valid path s → ∀ name, Reachable world s name → Available env (sibling s.dir name) := by
  intro s valid name reach
  cases Option.some.inj ((rootName_iff.mpr c.valid).symm.trans (rootName_iff.mpr valid))
  obtain ⟨f,member,rfl⟩ := List.mem_map.mp ((c.reachable name).mp reach)
  obtain ⟨prior,later,pos⟩ := List.append_of_mem member
  exact (c.transport prior f later pos).available

/-- Sufficiency uses only the directory resolver and raw replies. No
successful command trace, source guard, or actual observation is supplied. -/
theorem load_of_available (h : Honest env world path) (ideal : load (regular world) path = some files)
    (returns : ∀ s, Root.Valid path s → ∀ name, Reachable world s name →
      Available env (sibling s.dir name)) : load (observations env) path = some files := by
  obtain ⟨r,valid,reach,all⟩ := load_world (regular_stable world) ideal
  obtain ⟨_,_,_,_,_,_,snap⟩ := load_observed ideal
  apply load_replace ideal valid
  intro f hf
  obtain ⟨p,opened,ok,full,closed⟩ := returns r valid f.1 ((reach _).mpr (List.mem_map_of_mem hf))
  obtain ⟨entry,reg⟩ := h.opened opened
  have bytes := all f hf
  rw [entry,Option.map_some] at bytes
  refine ⟨p.read,?_,reg.same,reg.stable,Nat.le_of_eq full.symm,beq_iff_eq.mpr closed,
    (Option.some.inj bytes).symm,List.ne_nil_of_length_pos (snap.sizes f hf).2.2.1,?_⟩
  · rw [observations,opened,Option.bind_some,ReadPort.report,ite_eq_left ok]
  · intro nul
    have := (snap.bytes f hf).2 0 nul
    omega

theorem load_available (h : Honest env world path) :
    load (observations env) path = some files ↔ load (regular world) path = some files ∧
      ∀ s, Root.Valid path s → ∀ name, Reachable world s name → Available env (sibling s.dir name) := by
  constructor
  · intro ok
    obtain ⟨_,c⟩ := closure h ok
    exact ⟨load_regular h.stable ok,c.available⟩
  · exact fun ⟨ideal,returns⟩ => load_of_available h ideal returns

/-- Exact descriptor closure. For an independent sufficient condition
without any execution witnesses use `load_available`. -/
theorem load_exact (h : Honest env world path) :
    load (observations env) path = some files ↔ load (regular world) path = some files ∧
      ∃ r, Closure env world path files r :=
  ⟨fun ok => ⟨load_regular h.stable ok,closure h ok⟩,
   fun ⟨ideal,_,c⟩ => load_of_available h ideal c.available⟩

/-- Construct both the actual load and all of its command witnesses from
an ideal resolution and descriptor availability, not from trace premises. -/
theorem load_with_transport (h : Honest env world path)
    (ideal : load (regular world) path = some files)
    (returns : ∀ s, Root.Valid path s → ∀ name, Reachable world s name →
      Available env (sibling s.dir name)) :
    load (observations env) path = some files ∧ ∃ r, Closure env world path files r := by
  have ok := load_of_available h ideal returns
  exact ⟨ok,closure h ok⟩

/-- A missing lookup/open or unavailable descriptor on *any* reached call
prevents the entire load. No successful resolution or reachability premise. -/
theorem reject (h : Honest env world path) (call : ReadCall (observations env) path q d m)
    (bad : ¬ Available env q) : load (observations env) path = none := by
  apply Option.eq_none_iff_forall_ne_some.mpr
  intro files ok
  obtain ⟨_,c⟩ := closure h ok
  obtain ⟨_,t⟩ := c.at_call call
  exact bad t.available

/-- A short read, encoded syscall error or failed close rejects even if
other fields of the same retry were already read. A descriptor too large
for this site stops before the command. Otherwise exhibit both executions. -/
theorem reject_return (h : Honest env world path) (call : ReadCall (observations env) path q d m)
    (opened : env q = some p) (bad : p.err ≠ none ∨ p.r.x.r 0 < p.size ∨ p.c.x.r 0 ≠ 0) :
    load (observations env) path = none ∧
    (p.size ≤ m → ∃ u z, p.Execution d m u z ∧ p.result u z = none ∧
      source (observations env) q d m = none) := by
  constructor
  · apply reject h call
    rintro ⟨_,other,ok,full,closed⟩
    cases Option.some.inj (opened.symm.trans other)
    rcases bad with bad | short | bad
    · exact bad ok
    · exact (Nat.ne_of_lt short) full
    · exact bad closed
  · intro within
    obtain ⟨u,z,ran,eq⟩ := h.command call opened within
    exact ⟨u,z,ran,ran.reject bad,by rw [eq,ran.reject bad]; rfl⟩

end FormLang.Stage2.ProofInbox.ReadEnv
