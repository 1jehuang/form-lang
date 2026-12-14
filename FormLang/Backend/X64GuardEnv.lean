import FormLang.Backend.X64GuardHomes

/-! Guarded CFG traces interleaved with foreign writes to arbitrary shared
cells. A foreign step may store any 64-bit value at any address, including
cells the native code loads, stores or branches on, but changes no CPU state.
Each native trace still has a coherent source trace in which foreign steps
appear as the same memory updates, and every ordinary load still runs with an
empty local FIFO. Values read are whatever the environment left: nothing is
claimed about them beyond the 64-bit bound. -/
namespace FormLang.Backend.X64.TsoCfg.GuardEnv
open Sys.Tso Control.Fence

/-- Foreign memory update: arbitrary 64-bit memory, unchanged CPUs. -/
def Foreign (x y : Machine) : Prop := y.cpus = x.cpus ∧ ∀ a, y.mem a < W64

def EnvStep (x y : Machine) : Prop := Step x y ∨ Foreign x y

/-- Source counterpart: a sampled step or the same foreign memory update. -/
def SourceStep (c d : Control.Machine) : Prop :=
  SampleStep c d ∨ (d.cpus = c.cpus ∧ ∀ a, d.mem a < W64)

theorem env_sim {x xs} (tr : Prefix.Trace EnvStep x xs) {c}
    (rel : Related c x) (inv : WordInv c) :
    ∃ cs, Prefix.Trace SourceStep c cs ∧ Prefix.Aligned Related cs xs := by
  induction tr generalizing c with
  | stop => exact ⟨_,.stop _,.cons rel .nil⟩
  | @next x y ys act _ ih =>
    rcases act with act | ⟨cpus,words⟩
    · obtain ⟨d,event,rd⟩ := step_sim rel act (inv.safe _ (.refl _))
      have id : WordInv d := by
        rcases event with rfl | st
        · exact inv
        · exact inv.run (.step st (.refl _))
      obtain ⟨cs,ts,aligned⟩ := ih rd id
      exact ⟨c::cs,.next (.inl event) ts,.cons rel aligned⟩
    · let d : Control.Machine := ⟨c.cpus,y.mem⟩
      have rd : Related d y := by
        refine ⟨rfl,by simp [d,cpus,rel.len],fun i hc hx => ?_⟩
        have hx' : i < x.cpus.length := cpus ▸ hx
        simpa [d,cpus] using rel.cpu i hc hx'
      obtain ⟨cs,ts,aligned⟩ := ih rd ⟨words,inv.2⟩
      have event : SourceStep c d := .inr ⟨rfl,words⟩
      exact ⟨c::cs,.next event ts,.cons rel aligned⟩

private theorem env_run {g gs} (run : Prefix.Trace SourceStep g gs) :
    ∀ d ∈ gs, EnvRun g d := by
  induction run with
  | stop => intro d hd; cases List.mem_singleton.mp hd; exact .refl _
  | next h _ ih =>
    intro d hd
    rcases List.mem_cons.mp hd with rfl | hd
    · exact .refl _
    · rcases h with (rfl | h) | ⟨eq,_⟩
      · exact ih d hd
      · exact .step h (ih d hd)
      · exact .env eq (ih d hd)

/-- Every native ordinary load in any guarded trace with foreign shared
writes has a drained local FIFO. -/
theorem load_drained {s xs}
    (tr : Prefix.Trace EnvStep (compileMachine (transform s)) xs)
    (inv : WordInv s) (empty : ∀ u ∈ s.cpus, u.buf = [])
    {x} (seen : x ∈ xs) {v} (cpu : v ∈ x.cpus) {rd ra} (ld : fetch v = some (.ld rd ra)) :
    v.buf = [] := by
  obtain ⟨gs,run,alignment⟩ := env_sim tr (compile_related _) (GuardTrace.transform_words inv)
  obtain ⟨g,hg,rel⟩ := alignment.right_mem x seen
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp cpu
  have hgi : i < g.cpus.length := rel.len.symm ▸ hi
  obtain ⟨load,buf⟩ := GuardTrace.at_load (rel.cpu i hgi hi) ld
  have reach := env_run run g hg
  have member := List.getElem_mem hgi
  have image : g.cpus[i].image ∈ (transform s).cpus.map Control.Cpu.image := by
    rw [← reach.images]; exact List.mem_map_of_mem member
  obtain ⟨u,hu,eq⟩ := List.mem_map.mp image
  obtain ⟨source,_,rfl⟩ := List.mem_map.mp hu
  rw [buf]
  apply place_safe_env reach _ member (p := source.image) eq.symm load
  intro w hw
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hw
  exact empty t ht

theorem image_at {a xs} (tr : Prefix.Trace EnvStep a xs) {x} (seen : x ∈ xs) :
    x.cpus.map Cpu.image = a.cpus.map Cpu.image := by
  induction tr with
  | stop => cases List.mem_singleton.mp seen; rfl
  | next act rest ih =>
    rcases List.mem_cons.mp seen with rfl | seen
    · rfl
    rw [ih seen]
    rcases act with act | ⟨eq,_⟩
    · exact GuardTrace.image_at (.next act (.stop _)) (by simp)
    · rw [eq]

/-- Bytes-checked version: at every native load the supplied bytes decode to
that load and the local FIFO is drained, despite foreign shared writes. -/
theorem load_bytes {s xs} (tr : Prefix.Trace EnvStep (compileMachine (transform s)) xs)
    (inv : WordInv s) (empty : ∀ u ∈ s.cpus, u.buf = [])
    {x} (seen : x ∈ xs) (j : Nat) (hx : j < x.cpus.length) (hs : j < s.cpus.length)
    {bytes} (ok : GuardTrace.admit s.cpus[j].image bytes) {rd ra}
    (ld : fetch x.cpus[j] = some (.ld rd ra)) :
    x.cpus[j].buf = [] ∧ dec ((bytes.map UInt8.toNat).drop (bpos x.cpus[j].image x.cpus[j].pc.toNat)) =
      some (.ld rd ra,blen (.ld rd ra)) := by
  refine ⟨load_drained tr inv empty seen (List.getElem_mem hx) ld,?_⟩
  have atPC := congrArg (fun codes => codes[j]?) (image_at tr seen)
  simp [compileMachine,compileCpu,transform,instrument,List.getElem?_eq_getElem hx,
    List.getElem?_eq_getElem hs] at atPC
  unfold fetch fetchX at ld
  split at ld
  · obtain ⟨hk,eq⟩ := List.getElem?_eq_some_iff.mp ld
    have info := (GuardTrace.decoded ok).2
    rw [← atPC] at info
    have got := (info _ hk).2.1
    rw [eq] at got
    exact got
  · contradiction

/-- Register-allocated, byte-certified images under foreign shared writes. -/
theorem homes_load_bytes {s xs bytes} (images : Homes.Images s bytes) (inv : WordInv s)
    (empty : ∀ u ∈ s.cpus, u.buf = [])
    (tr : Prefix.Trace EnvStep (compileMachine (transform (Homes.allocate s))) xs)
    {x} (seen : x ∈ xs) (j : Nat) (hx : j < x.cpus.length) (hs : j < s.cpus.length) {rd ra}
    (ld : fetch x.cpus[j] = some (.ld rd ra)) :
    x.cpus[j].buf = [] ∧ dec (((bytes j).map UInt8.toNat).drop
      (bpos x.cpus[j].image x.cpus[j].pc.toNat)) = some (.ld rd ra,blen (.ld rd ra)) := by
  have clear : ∀ u ∈ (Homes.allocate s).cpus, u.buf = [] := by
    intro v hv
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hv
    exact empty u hu
  have ha : j < (Homes.allocate s).cpus.length := by simpa [Homes.allocate] using hs
  have ok : GuardTrace.admit (Homes.allocate s).cpus[j].image (bytes j) := by
    have eq := images j hs
    rw [Homes.emit,ite_eq_left (images.admitted _ (List.getElem_mem hs))] at eq
    apply decide_eq_true
    simpa only [Homes.allocate,List.getElem_map,Homes.allocateCpu] using eq
  exact load_bytes tr (Homes.allocated_inv inv) clear seen j hx ha ok ld

/-- Guard erasure: a foreign update keeps `Projects` by taking the same memory. -/
private theorem unguard {s g gs xs} (p : Projects s g) (tr : Prefix.Trace SourceStep g gs)
    (paired : Prefix.Aligned Related gs xs) :
    ∃ ss, Prefix.Trace SourceStep s ss ∧ Prefix.Aligned GuardTrace.Observes ss xs := by
  induction tr generalizing s xs with
  | stop =>
    cases paired with
    | cons h tail => cases tail; exact ⟨_,.stop _,.cons ⟨_,p,h⟩ .nil⟩
  | @next a b bs event _ ih =>
    cases paired with
    | cons h tail =>
      rcases event with (rfl | act) | ⟨cpus,words⟩
      · obtain ⟨ss,path,aligned⟩ := ih p tail
        exact ⟨_,.next (.inl (.inl rfl)) path,.cons ⟨_,p,h⟩ aligned⟩
      · obtain ⟨u,move,next⟩ := project_step p act
        obtain ⟨ss,path,aligned⟩ := ih next tail
        exact ⟨_,.next (.inl move) path,.cons ⟨_,p,h⟩ aligned⟩
      · let u : Control.Machine := ⟨s.cpus,b.mem⟩
        have next : Projects u b := by
          refine ⟨rfl,by simp [u,cpus,p.length],fun i hs hb => ?_⟩
          have ha : i < a.cpus.length := cpus ▸ hb
          simpa [u,cpus] using p.cpu i hs ha
        obtain ⟨ss,path,aligned⟩ := ih next tail
        have move : SourceStep s u := .inr ⟨rfl,words⟩
        exact ⟨_,.next move path,.cons ⟨_,p,h⟩ aligned⟩

/-- Register allocation erasure, again matching foreign steps exactly. -/
private theorem unmap {s a as xs} (rel : Homes.Related s a) (tr : Prefix.Trace SourceStep a as)
    (paired : Prefix.Aligned GuardTrace.Observes as xs) :
    ∃ ss, Prefix.Trace SourceStep s ss ∧ Prefix.Aligned Homes.Observes ss xs := by
  induction tr generalizing s xs with
  | stop =>
    cases paired with
    | cons h tail => cases tail; exact ⟨_,.stop _,.cons ⟨_,rel,h⟩ .nil⟩
  | @next a b bs event _ ih =>
    cases paired with
    | cons h tail =>
      rcases event with (rfl | act) | ⟨cpus,words⟩
      · obtain ⟨ss,path,aligned⟩ := ih rel tail
        exact ⟨_,.next (.inl (.inl rfl)) path,.cons ⟨_,rel,h⟩ aligned⟩
      · obtain ⟨u,move,next⟩ := Homes.step rel act
        obtain ⟨ss,path,aligned⟩ := ih next tail
        exact ⟨_,.next (.inl (.inr move)) path,.cons ⟨_,rel,h⟩ aligned⟩
      · let u : Control.Machine := ⟨s.cpus,b.mem⟩
        have next : Homes.Related u b := by
          refine ⟨rfl,by simp [u,cpus,rel.length],fun i hs hb => ?_⟩
          have ha : i < a.cpus.length := cpus ▸ hb
          simpa [u,cpus] using rel.cpu i hs ha
        obtain ⟨ss,path,aligned⟩ := ih next tail
        have move : SourceStep s u := .inr ⟨rfl,words⟩
        exact ⟨_,.next move path,.cons ⟨_,rel,h⟩ aligned⟩

/-- Every native trace of the allocated, guarded image interleaved with
arbitrary foreign shared writes has one original source trace, with the same
foreign updates, preserving memory, registers through `homeO` and FIFOs. -/
theorem homes_trace {s xs} (ok : Homes.Admitted s) (inv : WordInv s)
    (tr : Prefix.Trace EnvStep (compileMachine (transform (Homes.allocate s))) xs) :
    ∃ ss, Prefix.Trace SourceStep s ss ∧ Prefix.Aligned Homes.Observes ss xs := by
  obtain ⟨gs,run,aligned⟩ := env_sim tr (compile_related _)
    (GuardTrace.transform_words (Homes.allocated_inv inv))
  obtain ⟨as,path,guarded⟩ := unguard (initial _) run aligned
  exact unmap (Homes.initial ok) path guarded

end FormLang.Backend.X64.TsoCfg.GuardEnv
