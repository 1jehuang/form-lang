import FormLang.Stage2.ProofPathStore

/-! Raw ELF egress for both scalar and patched applications. Invalid
output requests need neither permission to open a directory nor a trace
for a path command. All results concern the one pre-state of the store.
The argument pointer names the path in actual memory, not a separately
selected basename or a predeclared random suffix. -/
namespace FormLang.Stage2.ProofGate.Egress
open Artifact (Bytes)
open HostPath (Parts)
open NativeFileProtocol (Identity)
open LinuxMetadata (Plan Cursor Opened Returned Release)
open LinuxPath
open HostFile (Request)

structure Output where
  store : Store
  buf : Buffer
  ptr : Nat
  packets : Plan
  obs : HostFile.Write
  we : Option (Fin 4095)
  pe : Option (Fin 4095)

abbrev Output.raw (j : Output) (m : Nat → Nat) := input j.buf m j.ptr

noncomputable def Output.plan (j : Output) (seed : Bytes) (m : Nat → Nat) (s : Parts) : Plan :=
  install seed j.buf.layout (pointer j.buf m j.ptr s) j.packets

abbrev Output.scanned (j : Output) (m : Nat → Nat) := HostPath.pathname (j.raw m) j.ptr 3

/-- The only assumptions after driver approval are execution permissions
and the external packet, pin and continuity contracts. The installed
packName step is the actual guest interval, not a gap chosen by the OS. -/
def Output.Ready (j : Output) (seed : Bytes) (m : Nat → Nat) (bs : Bytes) :=
  ∀ s, j.scanned m = some s → Access seed j.buf m j.ptr s bs (j.plan seed m s)
    (j.store.dir s) j.obs j.we j.pe

variable {j : Output} {m : Nat → Nat} {n : Nat} {bs seed : Bytes} {s : Parts}
  {r : Request} {after : Bool × HostPath.Files}

/-- Both physical source and destination of the one rename, in the
same directory. Even parent release errors cannot invalidate this commit. -/
def Committed (g : Buffer) (p : Plan) (s : Parts) :=
  let parent := p.directory.x.r 0
  ∃ c : Returned p.c, ∃ t d u,
    PathCall g.layout c.next (.sibling parent) p.sibling.reply t 53000 (sibling g p s) ∧
    PathCall g.layout (p.sibling.next t) (.target parent) p.target.reply d 52000 s.name ∧
    RenameCall g.layout (p.target.next d) parent .regular p.rename u s.name (random g.layout p.random.x) ∧
    u.value = 0 ∧ Release p u.next parent

structure Issued (j : Output) (seed : Bytes) (m : Nat → Nat) (bs : Bytes) (r : Request) (s : Parts)
    (after : Bool × HostPath.Files) : Prop where
  scanned : j.scanned m = some s
  ready : HostPath.prepare (j.raw m) = some (s,bs)
  service : let p := j.plan seed m s
            ∃ v, ∃ reached : Option (Opened p × Cursor),
              Run seed j.buf m j.ptr s bs p (j.store.dir s) r j.obs v reached after.1
                (projected j.store j.buf s reached j.obs j.we j.pe r bs) ∧
              after = j.store.after j.buf m j.ptr s reached j.obs j.we j.pe r ∧
              Effect j.store j.buf s reached j.obs bs after.1 after

/-- No separate success premise on the file operation. -/
inductive Outcome (j : Output) (seed : Bytes) (m : Nat → Nat) (bs : Bytes) (r : Request) :
    Bool × HostPath.Files → Prop where
  | invalid (bad : j.scanned m = none) (reject : HostPath.prepare (j.raw m) = none)
      (noPack : ¬∃ s y z, WritePack seed j.buf.layout j.buf.frame (start j.buf m j.ptr) s y z) :
      Outcome j seed m bs r (false,j.store.files)
  | issued {s : Parts} {after : Bool × HostPath.Files} (run : Issued j seed m bs r s after) : Outcome j seed m bs r after

theorem output (verified : LinuxSeed.verify seed = true) (check : r.check bs = true)
    (ref : HostFile.referenceOK r.ref bs = true) (cand : HostFile.candidate m n = some bs)
    (os : j.Ready seed m bs) : ∃ after, Outcome j seed m bs r after := by
  have prep : HostPath.prepare (j.raw m) = (j.scanned m).map fun t => (t,bs) := prepare cand _ _
  cases h : j.scanned m with
  | none =>
    rw [h] at prep
    refine ⟨_,.invalid h prep ?_⟩
    obtain ⟨op,path,_⟩ := header cand j.buf j.ptr
    have fail : HostPath.pathname (j.raw m) (j.raw m 50001) (j.raw m 50000) = none := by
      rw [Output.raw,path,op]; exact h
    exact (no_path fail).2.2.2
  | some s =>
    rw [h] at prep
    have ready : HostPath.prepare (j.raw m) = some (s,bs) := prep
    obtain ⟨v,reached,b,done⟩ := run verified check ref cand ready (os s h)
    have eff := done.effect cand check ref
    refine ⟨_,.issued (s := s) ⟨h,ready,v,reached,?_,rfl,?_⟩⟩
    · rw [eff.status]; exact done
    · rw [eff.status]; exact eff

theorem Issued.raw (h : Issued j seed m bs r s after) :
    let p := j.packets
    after.1 = true ↔ ∃ d, p.handles .regular = some d ∧ p.transport d .regular bs.length (bs.length/8) := by
  obtain ⟨_,_,ran,_⟩ := h.service
  exact ran.result.raw

theorem Issued.entry (h : Issued j seed m bs r s after) :
    let id := j.store.pin s.parent
    after.2 id s.name = if after.1 then some bs else j.store.files id s.name := by
  obtain ⟨_,_,_,_,eff⟩ := h.service
  exact eff.target

theorem Issued.frame (h : Issued j seed m bs r s after) (id k)
    (apart : id = j.store.pin s.parent → k ≠ s.name ∧ k ≠ sibling j.buf j.packets s) :
    after.2 id k = j.store.files id k := by
  obtain ⟨_,_,_,_,eff⟩ := h.service
  exact eff.other id k apart

theorem Issued.committed (h : Issued j seed m bs r s after) (yes : after.1 = true) :
    let id := j.store.pin s.parent
    after.2 id s.name = some bs ∧ j.obs.stage.contents = bs ∧
    after.2 id (sibling j.buf j.packets s) = none ∧
    Committed j.buf (j.plan seed m s) s ∧ Renamed (j.plan seed m s) ∧
    ∀ u, r.ref = .supplied u → u.contents = bs := by
  obtain ⟨_,_,ran,_,eff⟩ := h.service
  have sites := ran.sites
  have trace := ran.trace
  obtain ⟨_,same,renamed⟩ := eff.success yes
  rw [yes] at sites trace eff
  exact ⟨eff.moved.1,same,eff.moved.2,sites.committed trace,renamed,ran.result.reference⟩

theorem Outcome.consumed (h : Outcome j seed m bs r after) (yes : after.1 = true) :
    ∃ s, Issued j seed m bs r s after ∧ after.2 (j.store.pin s.parent) s.name = some bs ∧
      j.obs.stage.contents = bs ∧ Committed j.buf (j.plan seed m s) s := by
  cases h with
  | invalid => contradiction
  | issued done =>
    obtain ⟨installed,same,_,commit,_⟩ := done.committed yes
    exact ⟨_,done,installed,same,commit⟩

theorem Outcome.unchanged (h : Outcome j seed m bs r after) (no : after.1 = false)
    (scan : j.scanned m = some s) :
    after.2 (j.store.pin s.parent) s.name = j.store.files (j.store.pin s.parent) s.name := by
  cases h with
  | invalid bad => cases bad.symm.trans scan
  | issued done =>
    cases Option.some.inj (done.scanned.symm.trans scan)
    exact done.entry.trans (ite_eq_right (by simp [no]))

end FormLang.Stage2.ProofGate.Egress
