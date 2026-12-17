import FormLang.Stage2.HostedDriverEntrySpec
import FormLang.Stage2.HostedDriverArgv

/-! The checked table scan and both positional arguments of `driver.form`.
The proof stops at `normal`. In particular the memory used for the compiler
input below is the request projection, not a premise about a service reply. -/
namespace FormLang.Stage2.HostedDriver.Entry
open ProofInbox (Root suffix)
open ProofInbox.Metadata (Inputs)
open HostPath (Parts)

variable {e : Inputs} {r : Root} {a : Parts} {x t s : St}

private theorem low (idx : Table.Indexed x.mem t) (i : Nat) (off : i ≠ 64) (hi : i < 1000) :
    t.mem i = x.mem i :=
  idx.frame i off (.inl hi) (.inl (by omega))

private theorem argWord (idx : Table.Indexed x.mem t) (i : Nat) (lo : 100000 ≤ i) (hi : i < 200000) :
    t.mem i = x.mem i :=
  idx.frame i (by omega) (.inr (by omega)) (.inl (by omega))

private theorem operand (idx : Table.Indexed x.mem t) {i : Nat} (hi : i < 64)
    (arg : Operand x.mem (x.mem i)) : Operand t.mem (t.mem i) := by
  rw [low idx i (by omega) (by omega)]
  have eq := argWord idx _ arg.lo arg.hi
  exact ⟨arg.lo,arg.hi,eq ▸ arg.nonempty,eq ▸ arg.nondash⟩

/-- Keep the resource list opaque when transporting the cursor and size. -/
private theorem resourceSize : Table.codes.length =
    (LinuxSeed.resourceWords LinuxSeed.hostText).length :=
  congrArg List.length (show Table.codes = LinuxSeed.resourceWords LinuxSeed.hostText from rfl)

private theorem argv (h : Input e r a x) (idx : Table.Indexed x.mem t) : Argv t := by
  have cursor := idx.p.trans (congrArg (300000 + ·) resourceSize)
  refine ⟨(low idx 0 (by decide) (by decide)).trans h.argc,operand idx (by decide) h.src,
    operand idx (by decide) h.dst,?_,cursor,idx.status⟩
  intro i lo hi
  exact (low idx i (by omega) (by omega)).trans (h.controls i lo hi)

/-- The two setup segments after the table leave the audit and internal
flags, both table columns and the entire string area in place. -/
private theorem keep (parsed : ArgvResult t s) (i : Nat)
    (region : (71 < i ∧ i < 3000) ∨ 100000 ≤ i) : header s i = t.mem i :=
  (compile_frame s.mem (s.regs R.src) i (.inr (by omega)) (by omega)).trans
    (parsed.frame i (by omega) (by omega))

private theorem logPath (idx : Table.Indexed x.mem t) (parsed : ArgvResult t s)
    {p : Nat} {bs : Artifact.Bytes} (arg : Operand x.mem p) (words : HostPath.Through x.mem p bs)
    (short : bs.length < 4096) (last : p + bs.length < 200000) : LogPath (header s) p bs := by
  have lo := arg.lo
  have cells : HostPath.cells (header s) p (bs.length + 1) = HostPath.cells x.mem p (bs.length + 1) := by
    apply HostedFile.cells_eq
    intro j hj
    exact (keep parsed _ (.inr (by omega))).trans (argWord idx _ (by omega) (by omega))
  refine ⟨lo,arg.hi,short,?_⟩
  rw [HostPath.through_exact,cells]
  exact HostPath.through_exact.mp words

private theorem nonempty {m : Mem} {p : Nat} {bs : Artifact.Bytes} (arg : Operand m p)
    (words : HostPath.Through m p bs) : bs ≠ [] := by
  intro empty
  rw [empty,HostPath.Through] at words
  exact arg.nonempty words

private theorem logLiteral (parsed : ArgvResult t s) (id : Nat) (small : id < 1000)
    (span : Table.Span t.mem (t.mem (1000+id)) (t.mem (2000+id))) :
    LogLiteral (header s) id := by
  have ptr := keep parsed (1000+id) (.inl ⟨by omega,by omega⟩)
  have len := keep parsed (2000+id) (.inl ⟨by omega,by omega⟩)
  have lo := span.low
  constructor
  · rw [ptr]; exact lo
  · rw [ptr,len]; exact Nat.le_of_lt span.high
  · rw [len]; exact span.positive
  · rw [ptr,len]
    intro i hi
    rw [keep parsed _ (.inr (by omega))]
    exact span.bytes i hi

private theorem punctuation (parsed : ArgvResult t s) (i : Nat) (lo : 3000 ≤ i) (hi : i ≤ 3004) :
    header s i < 256 := by
  rw [header,compile_frame _ _ _ (.inr (by omega)) (by omega)]
  obtain ⟨_,lf,space,dash,gt,last⟩ := parsed.stores
  have slots : i = 3000 ∨ i = 3001 ∨ i = 3002 ∨ i = 3003 ∨ i = 3004 := by omega
  rcases slots with rfl | rfl | rfl | rfl | rfl <;> omega

/-- Both NULs are included in the separation facts for the compiler: the
root is below sibling scratch and the indexed suffix lies above it. -/
private theorem mounted (h : Input e r a x) (idx : Table.Indexed x.mem t) (parsed : ArgvResult t s)
    (source : LogPath (header s) (s.regs R.src) e.path)
    (last : s.regs R.src + e.path.length < 200000) :
    HostedCompile.Resolve.Initial e r ⟨fun _ => 0,header s⟩ := by
  have audit : header s 79 = 0 := by
    rw [keep parsed 79 (.inl (by decide)),low idx 79 (by decide) (by decide),h.audit]
  have internal : header s 131 = 0 := by
    rw [keep parsed 131 (.inl (by decide)),low idx 131 (by decide) (by decide)]
    exact h.controls _ (by decide) (by decide)
  have ptr := keep parsed 1013 (.inl (by decide))
  have literal : HostedCompile.Entry.Placed (header s) (header s 1013) suffix := by
    rw [ptr]
    exact ⟨idx.literal.keep (fun i lo _ => keep parsed i (.inr lo)),idx.literal.low,
      idx.literal.high,idx.literal.apart⟩
  have apart : HostedCompile.Resolve.Away (header s 1013) suffix := by
    rw [ptr]
    have lo := idx.low
    have hi := idx.high
    exact ⟨⟨.inr (by omega),.inl (by omega)⟩,.inl (by omega)⟩
  have root : HostedCompile.Entry.Placed (header s) (s.regs R.src) e.path :=
    ⟨source.words,source.lo,by omega,.inl (by omega)⟩
  have pathApart : HostedCompile.Resolve.Away (s.regs R.src) e.path :=
    ⟨⟨.inl last,.inl (by omega)⟩,.inl (by omega)⟩
  have follow : e.followRoot = (header s 79 == 0) := by rw [audit]; exact h.follow
  exact ⟨⟨rfl,show header s 79 ≤ 1 by omega,h.valid,root,literal⟩,follow,internal,pathApart,apart⟩

/-- Executing the real table scan followed by ordinary argv parsing suffices
for both the slot 23 entry contract and all caller-side reporting inputs. -/
theorem prepare_indexed (initial : Input e r a x) :
    ∃ s, Run B.entry x B.normal s [] ∧ Ready e r a s ∧ ∃ t, Table.Indexed x.mem t ∧ ArgvResult t s := by
  obtain ⟨t,scan,idx⟩ := Table.options x initial.bounded initial.text initial.empty
  obtain ⟨s,run,parsed⟩ := argv_run (argv initial idx)
  have src := parsed.src.trans (low idx 2 (by decide) (by decide))
  have dst := parsed.out.trans (low idx 3 (by decide) (by decide))
  have source := logPath idx parsed initial.src initial.root initial.valid.short initial.sourceEnd
  have target := logPath idx parsed initial.dst initial.out.words initial.out.window.2.1 initial.targetEnd
  have sourceEnd := initial.sourceEnd
  have targetEnd := initial.targetEnd
  rw [← src] at source sourceEnd
  rw [← dst] at target targetEnd
  have out : HostPath.Valid (header s) (s.regs R.out) 3 a :=
    ⟨target.words,by rw [dst]; exact initial.out.window,initial.out.separated,initial.out.legal⟩
  have bounded := parsed.bounded idx.bounded (by rw [← resourceSize,Table.codes_length]; decide)
  have status : header s 64 = 1 :=
    (compile_frame _ _ _ (.inl (by decide)) (by decide)).trans parsed.status
  exact ⟨s,scan.thenSilent run,⟨parsed.normal,bounded,mounted initial idx parsed source sourceEnd,
    out,source,target,sourceEnd,targetEnd,nonempty initial.src initial.root,
    nonempty initial.dst initial.out.words,punctuation parsed,logLiteral parsed 10 (by decide) idx.elf,
    logLiteral parsed 141 (by decide) idx.bytes,status⟩,t,idx,parsed⟩

theorem prepare (initial : Input e r a x) :
    ∃ s, Run B.entry x B.normal s [] ∧ Ready e r a s := by
  obtain ⟨s,path,ready,_⟩ := prepare_indexed initial
  exact ⟨s,path,ready⟩

end FormLang.Stage2.HostedDriver.Entry
