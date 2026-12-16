import FormLang.Stage2.ProofUnpackMetadata
import FormLang.Stage2.ProofHosted

/-! Relate the scalar launch to raw metadata and read replies. The ideal
resolver uses only the stable directory. Packet readiness is needed on its
least import closure, not on a supplied snapshot or the whole directory.
We inherit the path binding, stat unpack, Linux memory and command handoff
cuts of `ProofUnpackMetadata`. The resolver, planner and scalar selection
here are host functions, not executions of the host control program. -/
namespace FormLang.Stage2.ProofGate
open Artifact (Bytes codes)
open ProofInbox ProofSource

variable {seed bs : Bytes} {e : Metadata.Inputs} {world : Directory}
  {files : Files} {cs : List Nat} {t : Transcript}

def PacketsReady (e : Metadata.Inputs) (world : Directory) : Prop :=
  ∀ r, Root.Valid e.path r → ∀ name, Reachable world r name →
    (e.packet (sibling r.dir name)).ready

/-- A successful launch and its actual metadata, read and unpack commands.
The seed of the launch is the seed executing each payload command. -/
structure Acquired (seed : Bytes) (e : Metadata.Inputs) (world : Directory)
    (files : Files) (cs : List Nat) : Prop where
  started : launch seed (observations e.env) e.path = some (files,cs)
  commands : Metadata.Inputs.Exact seed e world

theorem Acquired.verified (a : Acquired seed e world files cs) : LinuxSeed.verify seed = true :=
  (launch_iff.mp a.started).1

theorem Acquired.loaded (a : Acquired seed e world files cs) :
    load (observations e.env) e.path = some files := (launch_iff.mp a.started).2.1

theorem Acquired.selection (a : Acquired seed e world files cs) :
    ∃ p, From true files p ∧ Selected p cs := (launch_iff.mp a.started).2.2

theorem Acquired.closure (a : Acquired seed e world files cs) :
    ∃ r, ReadEnv.UnpackedClosure seed e.env world e.path files r :=
  a.commands.toUnpackExact.closure a.loaded

theorem Acquired.ideal (a : Acquired seed e world files cs) :
    load (regular world) e.path = some files :=
  (a.commands.load_iff.mp ⟨a.loaded,a.closure⟩).1

theorem Acquired.ready (a : Acquired seed e world files cs) : PacketsReady e world :=
  (a.commands.load_iff.mp ⟨a.loaded,a.closure⟩).2

/-- Recover every command witness from a launch, not from assumed reads. -/
theorem acquire (h : e.Honest world) (maps : ReadEnv.Mappings e.env e.path)
    (started : launch seed (observations e.env) e.path = some (files,cs)) :
    Acquired seed e world files cs :=
  ⟨started,Metadata.Inputs.unpack_exact (launch_iff.mp started).1 h maps⟩

/-- No metadata or execution witness, parsed program or proof transcript
is required in the sufficient direction. Failed seed checks are included. -/
theorem acquire_iff (h : e.Honest world) (maps : ReadEnv.Mappings e.env e.path) :
    launch seed (observations e.env) e.path = some (files,cs) ↔
      LinuxSeed.verify seed = true ∧ load (regular world) e.path = some files ∧
      PacketsReady e world ∧ ∃ p, From true files p ∧ Selected p cs := by
  constructor
  · intro started
    have a := acquire h maps started
    exact ⟨a.verified,a.ideal,a.ready,a.selection⟩
  · rintro ⟨verified,ideal,ready,choice⟩
    have commands := Metadata.Inputs.unpack_exact verified h maps
    exact launch_iff.mpr ⟨verified,(commands.load_iff.mpr ⟨ideal,ready⟩).1,choice⟩

/-- The same evidence and the same ELF work in the regular directory.
Conversely the only additional test is readiness of the raw packets. -/
theorem acquire_receipt_iff (h : e.Honest world) (maps : ReadEnv.Mappings e.env e.path) :
    receipt seed (observations e.env) e.path t bs = true ↔
      receipt seed (regular world) e.path t bs = true ∧ PacketsReady e world := by
  constructor
  · intro pass
    obtain ⟨_,_,started,p,ast,xs,ok⟩ := receipt_launch pass
    have a := acquire h maps started
    exact ⟨checks.mpr ⟨a.verified,_,a.ideal,verify_iff.mpr ⟨p,_,ast,xs,ok⟩⟩,a.ready⟩
  · rintro ⟨pass,ready⟩
    obtain ⟨verified,fs,ideal,ok⟩ := checks.mp pass
    have commands := Metadata.Inputs.unpack_exact verified h maps
    exact checks.mpr ⟨verified,fs,(commands.load_iff.mpr ⟨ideal,ready⟩).1,ok⟩

variable {q : Path} {d m : Nat} {src : List Nat} {port : ReadPort} {r : Root}

/-- The packet's original cursor, replies, descriptor and body. The read
state `u` in the metadata trace is precisely the one used for the guards
and payload handoff. `src` is measured RAM *before* the NUL test. -/
structure InputPayload (seed : Bytes) (e : Metadata.Inputs) (world : Directory)
    (q : Path) (d m : Nat) (src : List Nat) : Prop where
  entry : world q = some (e.packet q).body
  measured :
    let s := e.packet q
    let p := s.port (e.follow q)
    ∃ g u y z, ReadEnv.UnpackCall e.env e.path q d m p ∧ p.Unpacked seed d m g u y z ∧
      LinuxMetadata.InputTrace s.x s.input (e.request q d m) false
        (some (s.reader (e.follow q),u)) (some src) ∧ LinuxPack.ramWords g.layout z d p.size = src

private theorem InputPayload.of_run {g u y z}
    (issue : ReadEnv.UnpackCall e.env e.path q d m port)
    (run : port.Unpacked seed d m g u y z)
    (trace : LinuxMetadata.InputTrace (e.packet q).x (e.packet q).input (e.request q d m) false
      (some ((e.packet q).reader (e.follow q),u)) (some (LinuxPack.ramWords g.layout z d port.size)))
    (entry : world q = some port.contents) :
    InputPayload seed e world q d m (LinuxPack.ramWords g.layout z d port.size) := by
  have hit := issue.opened
  unfold Metadata.Inputs.env at hit
  split at hit <;> try contradiction
  cases Option.some.inj hit
  exact ⟨entry,g,u,y,z,issue,run,trace,rfl⟩

theorem InputPayload.of_transport
    (t : ReadEnv.MappedTransport seed e.env world e.path q d m src) :
    InputPayload seed e world q d m src := by
  obtain ⟨_,_,_,_,_,issue,run,trace,entry,ram⟩ := Metadata.Inputs.linked t
  rw [←ram]
  exact of_run issue run trace entry

theorem InputPayload.bytes (t : InputPayload seed e world q d m src) :
    src = codes (e.packet q).body := by
  obtain ⟨_,_,_,_,_,run,_,ram⟩ := t.measured
  exact ram.symm.trans run.words

theorem InputPayload.packed (t : InputPayload seed e world q d m src) :
    HostPacking.pack 1 src = some (e.packet q).body := by
  obtain ⟨_,_,_,_,_,run,_,ram⟩ := t.measured
  rw [←ram]; exact run.packed

theorem InputPayload.source (t : InputPayload seed e world q d m src) :
    ProofInbox.source (observations e.env) q d m = if 0 ∈ src then none else some src := by
  obtain ⟨_,_,_,_,issue,run,_,ram⟩ := t.measured
  have ne : src ≠ [] := List.ne_nil_of_length_pos (by
    rw [←ram,LinuxPack.ramWords_length]; exact Nat.pos_of_ne_zero issue.nonempty)
  simp only [ProofInbox.source,observations,issue.opened,Option.bind_some,Option.bind_eq_bind]
  rw [←Option.bind_assoc,←run.read.refines,run.result,ram]
  simp only [Option.bind_some,ne,false_or]

/-- Also holds before a later failure or for a body containing NUL. -/
theorem InputPayload.reached (commands : Metadata.Inputs.Exact seed e world)
    (issue : ReadEnv.UnpackCall e.env e.path q d m port) :
    InputPayload seed e world q d m (codes (e.packet q).body) := by
  obtain ⟨_,_,_,_,run,entry,_⟩ := commands.reached issue
  have trace := Metadata.Inputs.trace_of_execution issue.call issue.opened run.read
  rw [run.result] at trace
  have t := of_run issue run trace entry
  rw [←t.bytes]; exact t

private theorem Acquired.at_root (a : Acquired seed e world files cs) (valid : Root.Valid e.path r) :
    ReadEnv.UnpackedClosure seed e.env world e.path files r := by
  obtain ⟨_,c⟩ := a.closure
  cases Option.some.inj ((rootName_iff.mpr valid).symm.trans (rootName_iff.mpr c.valid))
  exact c

/-- Exactly the paths quantified in `PacketsReady` were touched. The
inherited `called` and `issued` also fix their destinations and limits. -/
theorem Acquired.touched (a : Acquired seed e world files cs) (valid : Root.Valid e.path r) :
    (∃ d m, ReadCall (observations e.env) e.path q d m) ↔
      ∃ name, Reachable world r name ∧ q = sibling r.dir name := by
  have c := a.at_root valid
  constructor
  · rintro ⟨d,m,call⟩
    obtain ⟨_,f,_,pos,eq,_⟩ := (c.called q d m).mp call
    exact ⟨f.1,(c.reachable _).mpr (List.mem_map_of_mem (List.mem_iff_append.mpr ⟨_,_,pos⟩)),eq⟩
  · rintro ⟨name,reachable,rfl⟩
    obtain ⟨f,mem,rfl⟩ := List.mem_map.mp ((c.reachable name).mp reachable)
    obtain ⟨prior,later,pos⟩ := List.append_of_mem mem
    exact ⟨_,_,(read_position a.loaded valid pos).1⟩

/-- Any list split, including positions in the middle of a retry batch. -/
theorem Acquired.position (a : Acquired seed e world files cs) (valid : Root.Valid e.path r)
    {prior f later} (pos : files = prior ++ f :: later) :
    let site := readSite prior f.1
    InputPayload seed e world (sibling r.dir f.1) site.1 site.2 f.2 ∧ 0 ∉ f.2 := by
  have t := (a.at_root valid).position prior f later pos
  exact ⟨InputPayload.of_transport t,(read_position a.loaded valid pos).2.1.valid.2.no_nul⟩

/-- The same plan that selects `cs` uses the unmodified root on the raw
Sys bypass, otherwise its normalized body and a postorder permutation of
*all* the measured siblings. No extra source or ordering is supplied. -/
theorem Acquired.text (a : Acquired seed e world files cs) :
    let raw := codes (e.packet e.path).body
    ∃ r more p, Root.Valid e.path r ∧ files = (codes r.stem,raw) :: more ∧
      InputPayload seed e world e.path 3500000 131072 raw ∧ From true files p ∧ Selected p cs ∧
      ((ProofImports.rawSys raw = true ∧ more = [] ∧ Planned true [] raw p) ∨
       (ProofImports.rawSys raw = false ∧ (ProofImports.parse raw).bad = false ∧
        ∃ post, more.Perm post ∧ ProofImports.Ordered files post ∧
          Planned true (ProofImports.emit post) (ProofImports.parse raw).body p)) := by
  obtain ⟨r,c⟩ := a.closure
  obtain ⟨_,more,pos,t⟩ := c.root_at
  have payload := InputPayload.of_transport t
  rw [payload.bytes] at pos payload
  obtain ⟨p,src,input⟩ := a.selection
  refine ⟨r,more,p,c.valid,pos,payload,src,input,?_⟩
  have loaded := a.loaded
  obtain ⟨resolved,planned⟩ := src
  have sections := ProofImports.resolve_iff.mpr resolved
  rw [pos] at loaded sections ⊢
  rcases load_complete loaded with ⟨raw,nil,sys⟩ | ⟨normal,good,post,perm,order,_,dfs⟩
  · cases Option.some.inj (sections.symm.trans sys)
    exact .inl ⟨raw,nil,planned⟩
  · cases Option.some.inj (sections.symm.trans dfs)
    exact .inr ⟨normal,good,post,perm,order,planned⟩

end FormLang.Stage2.ProofGate
