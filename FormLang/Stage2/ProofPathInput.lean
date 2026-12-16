import FormLang.Stage2.ProofPathABI

/-! The request name at stat and at open is determined by the resolver.
The syscall and the unpack command come from the *same* metadata trace.
`Access` assumes caller mapping, a permitted root pointer, the handoff
between the path command and stat, and the local pathname frame during
stat. It does not assume that the named file exists, that packing returns,
that a kernel-visible path has been set, or that a descriptor is obtained. -/
namespace FormLang.Stage2.ProofGate
open ProofInbox LinuxPath
open Artifact (Bytes)
open Backend.X64 (XSt)
open LinuxMetadata (Reader InputTrace)

namespace Ingress

variable {seed : Bytes} {e : Metadata.Inputs} {q : Path} {d m : Nat} {g : Page}
  {missing : Bool} {reached : Option (Reader × XSt)} {out : Option (List Nat)}

structure Access (seed : Bytes) (e : Metadata.Inputs) (q : Path) (d m : Nat) (g : Page) : Prop where
  root : d = 3500000 → 100000 ≤ g.root ∧ g.root + e.path.length < 10000000
  launch : Launch g.l g.f g.x
  maps : PackAccess g.l g.x 51000 (ptr g.root d) (q.length+1)
  handoff : ∀ (s : HostPath.Parts) z, s.raw = q → ∀ h : ReadPack seed g.l g.f (g.start e q d m) s z,
    (e.packet q).x = h.cursor
  kernel : InputFrame g.l (e.packet q).x (e.packet q).input (e.request q d m)

def Pages (seed : Bytes) (e : Metadata.Inputs) :=
  ∀ ⦃q d m⦄, ReadCall (observations e.env) e.path q d m → ∃ g, Access seed e q d m g

structure Packed (seed : Bytes) (e : Metadata.Inputs) (q : Path) (d m : Nat) (g : Page) : Prop where
  name : ∃ s : HostPath.Parts, ∃ z, s.raw = q ∧
    ∃ h : ReadPack seed g.l g.f (g.start e q d m) s z, (e.packet q).x = h.cursor
  path : CString g.l (e.packet q).x.x (LinuxPort.addr 51000) q
  request : readRequest (ram g.l (g.start e q d m)) = e.request q d m

theorem Access.pack (a : Access seed e q d m g) (verified : LinuxSeed.verify seed = true)
    (call : ReadCall (observations e.env) e.path q d m) : Packed seed e q d m g := by
  obtain ⟨s,raw,path⟩ := parts call a.root
  obtain ⟨low,high⟩ := mode e d
  have accepted : HostPath.request (ram g.l (g.start e q d m)) = some s :=
    FileABI.accepted low (by omega) call.bounds.2.2.2 (.inl rfl) path
  have header := FileABI.header g.l (FileABI.place g.l g.x (ptr g.root d) q) (op e d)
    (ptr g.root d) d m 1
  have read : ram g.l (g.start e q d m) 50000 ≤ 2 := Nat.le_trans (Nat.le_of_eq header.1) high
  have atPtr : ram g.l (g.start e q d m) 50001 = ptr g.root d := header.2.1
  have maps : PackAccess g.l (g.start e q d m) 51000 (ram g.l (g.start e q d m) 50001)
      (s.raw.length+1) := by
    rw [atPtr,raw]
    exact (a.maps.copied ..).copied ..
  obtain ⟨z,h⟩ := read_run verified accepted read ((a.launch.copied ..).copied ..) maps
  have eq := a.handoff s z raw h
  refine ⟨⟨s,z,raw,h,eq⟩,?_,request call⟩
  rw [eq]; exact raw ▸ h.input

theorem Access.trace (a : Access seed e q d m g) (verified : LinuxSeed.verify seed = true)
    (call : ReadCall (observations e.env) e.path q d m)
    (run : InputTrace (e.packet q).x (e.packet q).input (e.request q d m) missing reached out) :
    Packed seed e q d m g ∧
    InputSites g.l (e.packet q).x (e.packet q).input (e.request q d m) q missing (reached.map Prod.fst) ∧
    (missing = true ↔ reached = none ∧ out = none ∧
      ∃ t, PathCall g.l (e.packet q).x (.input (e.follow q)) (e.packet q).input.path.reply t 51000 q ∧
        t.value = 18446744073709551614) := by
  have pack := a.pack verified call
  obtain ⟨s,z,raw,h,eq⟩ := pack.name
  have os := a.kernel
  have args := pack.request
  refine ⟨pack,?_⟩
  change _ ∧ (missing = true ↔ reached = none ∧ out = none ∧
      ∃ t, PathCall g.l (e.packet q).x (.input (e.request q d m).follow)
        (e.packet q).input.path.reply t 51000 q ∧ t.value = 18446744073709551614)
  have os' : InputFrame g.l h.cursor (e.packet q).input (readRequest (ram g.l (g.start e q d m))) :=
    by rw [← eq,args]; exact os
  have run' : InputTrace h.cursor (e.packet q).input (readRequest (ram g.l (g.start e q d m)))
      missing reached out := by rw [← eq,args]; exact run
  have sites := h.calls os' run'.1
  have bit := h.missing os' run'
  rw [← eq,args,raw] at sites bit
  exact ⟨sites,bit⟩

end Ingress

variable {seed : Bytes} {e : Metadata.Inputs} {world : ProofInbox.Directory}
  {files : Files} {cs : List Nat} {q : Path} {d m : Nat} {src : List Nat}

/-- Includes the first rejected request, not just positions of a complete
closure. No status or unpack witness is needed as a premise. -/
theorem input_paths (verified : LinuxSeed.verify seed = true) (honest : e.Honest world)
    (maps : ReadEnv.Mappings e.env e.path) (pages : Ingress.Pages seed e)
    (call : ReadCall (observations e.env) e.path q d m) :
    let s := e.packet q
    let out := (observations e.env q).bind (HostFile.read d m 1)
    ∃ g missing reached, Ingress.Packed seed e q d m g ∧
      InputTrace s.x s.input (e.request q d m) missing reached out ∧
      InputSites g.l s.x s.input (e.request q d m) q missing (reached.map Prod.fst) ∧
      (missing = true ↔ reached = none ∧ out = none ∧ ∃ t,
        PathCall g.l s.x (.input (e.follow q)) s.input.path.reply t 51000 q ∧
          t.value = 18446744073709551614) ∧
      (reached.isSome = true ↔ s.passed ∧ s.input.path.raw.size ≤ m) := by
  obtain ⟨g,access⟩ := pages call
  obtain ⟨missing,reached,run,_,guard⟩ := (Metadata.Inputs.unpack_exact verified honest maps).metadata call
  obtain ⟨pack,sites,bit⟩ := access.trace verified call run
  exact ⟨g,missing,reached,pack,run,sites,bit,guard⟩

/-- Pathname, metadata, read, close and the exact byte slice supplied by
command 6. The terminal unpack state need not be clean outside the span. -/
structure NamedInput (seed : Bytes) (e : Metadata.Inputs) (world : ProofInbox.Directory)
    (q : Path) (d m : Nat) (src : List Nat) : Prop where
  body : InputPayload seed e world q d m src
  paths : ∃ g, Ingress.Packed seed e q d m g ∧ ∃ t a,
    PathCall g.l (e.packet q).x (.input (e.follow q)) (e.packet q).input.path.reply t 51000 q ∧
    PathCall g.l ((e.packet q).input.path.next t) (.openRead (e.follow q)) (e.packet q).input.opened a 51000 q

theorem InputPayload.named (h : InputPayload seed e world q d m src)
    (verified : LinuxSeed.verify seed = true) (pages : Ingress.Pages seed e) :
    NamedInput seed e world q d m src := by
  obtain ⟨_,_,_,_,issue,_,run,_⟩ := h.measured
  obtain ⟨g,access⟩ := pages issue.call
  obtain ⟨pack,sites,_⟩ := access.trace verified issue.call run
  exact ⟨h,g,pack,sites.opened⟩

def NamedClosure (seed : Bytes) (e : Metadata.Inputs) (world : ProofInbox.Directory) (files : Files) :=
  ∀ ⦃r⦄, Root.Valid e.path r → ∀ ⦃prior f later⦄, files = prior ++ f :: later →
    let pair := readSite prior f.1
    NamedInput seed e world (sibling r.dir f.1) pair.1 pair.2 f.2 ∧ 0 ∉ f.2

theorem Acquired.named (a : Acquired seed e world files cs) (pages : Ingress.Pages seed e) :
    NamedClosure seed e world files := by
  intro r valid prior f later pos
  obtain ⟨body,clean⟩ := a.position valid pos
  exact ⟨body.named a.verified pages,clean⟩

end FormLang.Stage2.ProofGate
