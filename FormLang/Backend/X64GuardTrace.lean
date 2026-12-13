import FormLang.Backend.X64TsoWords
import FormLang.Sys.TsoControlProjection

/-! Guard insertion followed by static x64 CFG lowering. The observation
interface is the direct register/byte-cell TSO model, not SC or decoded bytes. -/
namespace FormLang.Backend.X64.TsoCfg.GuardTrace
open Sys.Tso Control.Fence

private theorem guard_code {u : Control.Cpu} {valid : TOp → Prop} (fence : valid .mfence)
    (code : ∀ o, Control.Instr.effect o ∈ u.image → valid o) :
    ∀ o, Control.Instr.effect o ∈ (instrument u).image → valid o := by
  intro o ho
  change Control.Instr.effect o ∈ place u.image at ho
  obtain ⟨k,hk⟩ := List.mem_iff_getElem?.mp ho
  obtain ⟨i,hi,⟨_,eq⟩ | ⟨_,eq⟩⟩ := slots hk
  · split at eq <;> cases eq
    exact fence
  · cases h : u.image[i] <;> rw [h,relocate] at eq <;> cases eq
    exact code _ (h ▸ List.getElem_mem hi)

theorem transform_inv {s} (inv : Control.Inv s) : Control.Inv (transform s) := by
  refine ⟨inv.1,?_⟩
  intro v hv
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hv
  obtain ⟨code,regs,buf⟩ := inv.2 u hu
  exact ⟨guard_code (valid := Control.booleanOp) trivial code,regs,buf⟩

theorem transform_words {s} (inv : WordInv s) : WordInv (transform s) := by
  refine ⟨inv.1,?_⟩
  intro v hv
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hv
  obtain ⟨code,regs,buf⟩ := inv.2 u hu
  exact ⟨guard_code (valid := WordOp) trivial code,regs,buf⟩

/-- Remove TEST stutters for the strict `Fence.trace` interface, retaining
an inverse that duplicates the *same* source state at each removed sample. -/
private theorem compress {g gs} (tr : Prefix.Trace SampleStep g gs) :
    ∃ ts, Prefix.Trace Control.Step g ts ∧ ∀ s ss, Prefix.Trace Sample s ss →
      Prefix.Aligned Projects ss ts →
      ∃ us, Prefix.Trace Sample s us ∧ Prefix.Aligned Projects us gs := by
  induction tr with
  | stop => exact ⟨_,.stop _,fun _ _ run rel => ⟨_,run,rel⟩⟩
  | @next a b bs act _ ih =>
    obtain ⟨ts,path,restore⟩ := ih
    rcases act with rfl | step
    · refine ⟨_,path,?_⟩
      intro s ss run rel
      obtain ⟨us,walk,pairs⟩ := restore s ss run rel
      have head : Projects s a := by cases run <;> cases path <;> cases rel <;> assumption
      exact ⟨_,.next (.inl rfl) walk,.cons head pairs⟩
    · refine ⟨_,.next step path,?_⟩
      intro s ss run rel
      cases rel with
      | cons head tail =>
        cases run with
        | stop => cases tail; cases path
        | next event rest =>
          obtain ⟨us,walk,pairs⟩ := restore _ _ rest tail
          exact ⟨_,.next event walk,.cons head pairs⟩

/-- Retain the guarded PC and the exact native phase (including TEST/JZ)
as well as the source PC, register file, FIFO and shared memory. -/
def Observes (s : Control.Machine) (x : Machine) : Prop :=
  ∃ g, Projects s g ∧ Related g x

theorem observations {s x} (h : Observes s x) :
    s.mem = x.mem ∧ s.cpus.length = x.cpus.length ∧
    ∀ i (hs : i < s.cpus.length) (hx : i < x.cpus.length),
      s.cpus[i].regs = x.cpus[i].regs ∧ s.cpus[i].buf = x.cpus[i].buf := by
  obtain ⟨g,p,r⟩ := h
  refine ⟨p.memory.trans r.mem,p.length.trans r.len,?_⟩
  intro i hs hx
  have hg : i < g.cpus.length := p.length ▸ hs
  rw [(p.cpu i hs hg).2]
  have data : ∀ {u v}, Match u v → u.regs = v.regs ∧ u.buf = v.buf := by
    intro u v m; cases m <;> exact ⟨rfl,rfl⟩
  exact data (u := g.cpus[i]) (r.cpu i hg hx)

private theorem compose {ss gs xs} (p : Prefix.Aligned Projects ss gs)
    (r : Prefix.Aligned Related gs xs) : Prefix.Aligned Observes ss xs := by
  induction p generalizing xs with
  | nil => cases r; exact .nil
  | cons head _ ih =>
    cases r with
    | cons h tail => exact .cons ⟨_,head,h⟩ (ih tail)

/-- Every native retirement or flush has one ordered source sample. TEST,
skip jumps and inserted MFENCEs stutter; FIFO publications remain visible.
No empty-buffer, termination, schedule or loop bound assumption. -/
theorem compile_trace_words {s xs} (tr : Prefix.Trace Step (compileMachine (transform s)) xs)
    (inv : WordInv s) :
    ∃ ss, Prefix.Trace Sample s ss ∧ Prefix.Aligned Observes ss xs := by
  obtain ⟨gs,run,native⟩ := TsoCfg.word_trace tr (transform_words inv)
  obtain ⟨ts,path,restore⟩ := compress run
  obtain ⟨us,walk,pairs⟩ := trace (initial s) path
  obtain ⟨ss,source,guarded⟩ := restore s us walk pairs
  exact ⟨ss,source,compose guarded native⟩

theorem compile_trace {s xs} (tr : Prefix.Trace Step (compileMachine (transform s)) xs)
    (inv : Control.Inv s) :
    ∃ ss, Prefix.Trace Sample s ss ∧ Prefix.Aligned Observes ss xs :=
  compile_trace_words tr (of_boolean inv)

private theorem at_load {s v rd ra} (rel : Match s v) (ld : fetch v = some (.ld rd ra)) :
    s.image[s.pc]? = some (.effect (.basic (.ld rd ra))) ∧ v.buf = s.buf := by
  cases rel with
  | tested h => rw [fetch_tested h] at ld; cases ld
  | start =>
    rw [fetch_start] at ld
    obtain ⟨i,hi,eq⟩ := Option.map_eq_some_iff.mp ld
    refine ⟨?_,rfl⟩
    cases i with
    | effect op =>
      cases op with
      | basic b => cases b <;> cases eq; exact hi
      | _ => cases eq
    | _ => cases eq

private theorem reachable {g gs} (run : Prefix.Trace SampleStep g gs) :
    ∀ d ∈ gs, Control.Run g d := by
  induction run with
  | stop => intro d hd; cases List.mem_singleton.mp hd; exact .refl _
  | next h _ ih =>
    intro d hd
    rcases List.mem_cons.mp hd with rfl | hd
    · exact .refl _
    · rcases h with rfl | h
      · exact ih d hd
      · exact .step h (ih d hd)

/-- Every CPU at every native load in any guarded trace has an empty FIFO.
The source safety theorem needs empty initial queues, but not a bound on
loop visits or on the time between issue and publication. -/
theorem load_drained_words {s xs} (tr : Prefix.Trace Step (compileMachine (transform s)) xs)
    (inv : WordInv s) (empty : ∀ u ∈ s.cpus, u.buf = [])
    {x} (seen : x ∈ xs) {v} (cpu : v ∈ x.cpus) {rd ra} (ld : fetch v = some (.ld rd ra)) :
    v.buf = [] := by
  obtain ⟨gs,run,alignment⟩ := TsoCfg.word_trace tr (transform_words inv)
  obtain ⟨g,hg,rel⟩ := alignment.right_mem x seen
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp cpu
  have hgi : i < g.cpus.length := rel.len.symm ▸ hi
  obtain ⟨load,buf⟩ := at_load (rel.cpu i hgi hi) ld
  have reach := reachable run g hg
  have member := List.getElem_mem hgi
  have image : g.cpus[i].image ∈ (transform s).cpus.map Control.Cpu.image := by
    rw [← Control.run_images reach]; exact List.mem_map_of_mem member
  obtain ⟨u,hu,eq⟩ := List.mem_map.mp image
  obtain ⟨source,_,rfl⟩ := List.mem_map.mp hu
  rw [buf]
  apply place_safe reach _ member (p := source.image) eq.symm load
  intro w hw
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hw
  exact empty t ht

theorem load_drained {s xs} (tr : Prefix.Trace Step (compileMachine (transform s)) xs)
    (inv : Control.Inv s) (empty : ∀ u ∈ s.cpus, u.buf = [])
    {x} (seen : x ∈ xs) {v} (cpu : v ∈ x.cpus) {rd ra} (ld : fetch v = some (.ld rd ra)) :
    v.buf = [] :=
  load_drained_words tr (of_boolean inv) empty seen cpu ld

end FormLang.Backend.X64.TsoCfg.GuardTrace
