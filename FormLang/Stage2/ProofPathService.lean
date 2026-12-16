import FormLang.Stage2.ProofPathData

/-! One raw output execution at the ELF service boundary. The projection
through stage below is for the public name, *not* a claim that the private
slot of this projection matches actual cleanup. The next layer uses the
reached unlink, not HostFile.Write.cleanupOK, for that slot. -/
namespace FormLang.Stage2.ProofGate.Egress
open Artifact (Bytes)
open HostPath (Parts key hex)
open LinuxPath
open LinuxMetadata (Plan Cursor Opened Opening Trace StageTrace Pinned Reached)
open HostFile (Request Directory)
open LinuxPort (addr)

variable {g : Buffer} {m : Nat → Nat} {n ptr k : Nat} {bs seed : Bytes} {s : Parts}
  {p : Plan} {v y : Cursor} {a : Opened p} {d : Directory} {r : Request}
  {o : HostFile.Write} {we pe : Option (Fin 4095)} {ok : Bool}
  {reached : Option (Opened p × Cursor)}

/-- Policy and reference come from the user. Names come from the actual
split and the *same* getrandom return used by the sibling builder. Neither
io nor the caller's choice of suffix is consulted. -/
def request (g : Buffer) (p : Plan) (s : Parts) (r : Request) : Request :=
  ⟨key s.name,key (hex (random g.layout p.random.x)),r.check,r.ref,none⟩

theorem private_key (g p s r) :
    HostFile.sibling (request g p s r).name (request g p s r).suffix =
      key (HostPath.stageName s.name (random g.layout p.random.x)) :=
  (HostPath.key_stageName ..).symm

/-- Independent external observations and memory frames. An unused
post-write stat packet may be completed with an error. The packName
gap is notably absent from these assumptions. -/
structure Device (g : Buffer) (v : Cursor) {p : Plan} (a : Opened p) (y : Cursor)
    (size : Nat) (o : HostFile.Write) (we pe : Option (Fin 4095)) : Prop where
  stat : LinuxMetadata.regular (p.after.reply.x.r 0) p.after.raw → o.stage.contents.length = p.after.raw.size
  frame : ∀ i ≤ size/8, p.packed.phys (addr (10000000+i)) = g.atWord (10000000+i) ∧
    OpenOS (g.atWord (10000000+i)) v a
  count : p.w.x.r 0 = LinuxFile.returned we o.stage.written
  read : Reached a y .regular size → ∀ success,
    LinuxMetadata.Finish a y .regular size (size/8) success →
      g.ReadOS a y size o pe (OpenOS (g.atWord (12000000+size/8)) v a)

theorem Device.service (h : Device g v a y bs.length o we pe)
    (installed : p.packName = stageGap seed g.layout k p.random) (room : bs.length/8 < 2000000) :
    g.Service v.x v a y bs.length o we pe := by
  refine ⟨h.stat,?_,h.count,?_⟩
  · intro i le
    obtain ⟨layout,os⟩ := h.frame i le
    exact ⟨layout,rfl,openFrame (i := 10000000+i) installed (by omega) (by omega) os⟩
  intro reach b fin
  exact (h.read reach b fin).map fun os =>
    ⟨rfl,openFrame (i := 12000000+bs.length/8) installed (by omega) (by omega) os⟩

/-- Raw prefix through exclusive creation. This excludes garbage success
packets for an unreached create, including after a short random return. -/
def Created (p : Plan) : Prop :=
  p.directory.x.r 0 ≤ 2147483647 ∧
  (LinuxMetadata.available .regular (p.prior.reply.x.r 0) p.prior.raw).isSome ∧
  p.random.x.r 0 = 16 ∧ p.create.x.r 0 ≤ 2147483647

theorem created (h : Opening v p .regular (some a)) : Created p := by
  have eq := h.exact
  simp only [LinuxMetadata.Plan.handles,Option.map_some] at eq
  split at eq
  · contradiction
  rename_i dir
  cases old : LinuxMetadata.available .regular (p.prior.reply.x.r 0) p.prior.raw with
  | none => rw [old] at eq; contradiction
  | some prior =>
    rw [old,Option.bind_some] at eq
    split at eq
    · rename_i full
      split at eq
      · contradiction
      rename_i fd
      exact ⟨Nat.le_of_not_gt dir,by simp [old],full,Nat.le_of_not_gt fd⟩
    · contradiction

abbrev pointer (g : Buffer) (m : Nat → Nat) (ptr : Nat) (s : Parts) := name (input g m ptr) s

/-- Caller stores and a pinned directory. The access and external service
premises are only required if the actual path is admitted. -/
structure Access (seed : Bytes) (g : Buffer) (m : Nat → Nat) (ptr : Nat) (s : Parts) (bs : Bytes)
    (p : Plan) (d : Directory) (o : HostFile.Write) (we pe : Option (Fin 4095)) : Prop where
  entry : WriteAccess g.layout g.frame (start g m ptr) s
  scratch : Scratch g bs.length
  gap : p.packName = stageGap seed g.layout (pointer g m ptr s) p.random
  paths : Effects seed g.layout g.frame (start g m ptr) s bs p
  pin : Created p → Pinned p d (key s.name) (key (hex (random g.layout p.random.x)))
  calls : ∀ v, AtDirectory seed g m ptr s bs v → ∀ a y, Opening v p .regular (some a) →
    ∀ b, StageTrace a y .regular bs.length (bs.length/8) b → Device g v a y bs.length o we pe

structure Run (seed : Bytes) (g : Buffer) (m : Nat → Nat) (ptr : Nat) (s : Parts) (bs : Bytes)
    (p : Plan) (d : Directory) (r : Request) (o : HostFile.Write) (v : Cursor)
    (reached : Option (Opened p × Cursor)) (ok : Bool) (out : Bool × Directory) : Prop where
  ports : LinuxSeed.portImage seed = some LinuxPort.code
  data : AtDirectory seed g m ptr s bs v
  trace : Trace v p .regular bs.length (bs.length/8) reached ok
  sites : PublishSites seed g.layout v p .regular bs.length (bs.length/8)
    (pointer g m ptr s) s reached ok
  fresh : Created p → d (key (HostPath.stageName s.name (random g.layout p.random.x))) = none
  wrote : ∀ a y, reached = some (a,y) → WriteSite (a.ports y) bs
  result : Published p bs d (request g p s r) o out ok

theorem run (verified : LinuxSeed.verify seed = true) (check : r.check bs = true)
    (ref : HostFile.referenceOK r.ref bs = true) (cand : HostFile.candidate m n = some bs)
    (ready : HostPath.prepare (input g m ptr) = some (s,bs))
    (os : Access seed g m ptr s bs p d o we pe) :
    ∃ v reached ok, Run seed g m ptr s bs p d r o v reached ok
      (stage d (project (request g p s r) reached o we pe) bs) := by
  have mode := (payload cand g ptr).2.2
  obtain ⟨v,done⟩ := (prepare_iff verified (fun _ => os.entry)).mp ready
  obtain ⟨next,b,trace⟩ := LinuxMetadata.trace_run v p .regular bs.length (bs.length/8)
  have raw : Trace v p (HostPath.mode (ram g.layout (start g m ptr))) bs.length (bs.length/8) next b := by
    unfold input at mode; rw [mode]; exact trace
  have sites := done.sites verified os.gap os.paths raw
  unfold input at mode
  rw [mode] at sites
  obtain ⟨_,_,decoded⟩ := LinuxSeed.verify_iff.mp verified
  have port := (LinuxSeed.verified_slots verified decoded).2.2.1.port
  have fresh : Created p → d (key (HostPath.stageName s.name (random g.layout p.random.x))) = none := by
    intro made
    rw [HostPath.key_stageName]
    exact (os.pin made).fresh made.2.2.2
  refine ⟨v,next,b,?_⟩
  cases next with
  | none =>
    have fail : b = false := trace.2
    have eq : stage d (project (request g p s r) (p := p) none o we pe) bs = (false,d) := by
      simp [stage,project,HostFile.publish]
    rw [eq]
    refine ⟨port,done,trace,sites,fresh,by simp,fail.symm,by simp [fail],fun _ _ _ => rfl,
      trace.raw (candidate_span cand).2.2.2.2,?_,by simp [fail]⟩
    intro q same
    apply HostFile.reference_exact (candidate_span cand).2.2.2.1
    rw [←same]; exact ref
  | some pair =>
    obtain ⟨a,y⟩ := pair
    have first : Opening v p .regular (some a) := trace.1
    have late : StageTrace a y .regular bs.length (bs.length/8) b := trace.2
    have service := (os.calls v done a y first b late).service os.gap (candidate_span cand).2.2.2.2
    obtain ⟨pad,zero⟩ := scratch cand os.scratch done
    obtain ⟨wrote,result⟩ := reached_result (r := request g p s r) (o := o) (we := we) (pe := pe)
      check ref cand first late (os.pin (created first))
      (service.pack.from_cursor os.scratch.same pad first) service.stat
      (service.stage_zero cand (fun _ => zero) first late)
    refine ⟨port,done,trace,sites,fresh,?_,result⟩
    intro a' y' eq
    cases Option.some.inj eq
    exact wrote

end FormLang.Stage2.ProofGate.Egress
