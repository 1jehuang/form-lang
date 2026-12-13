import FormLang.Backend.X64TsoCfgGpFence
import FormLang.Backend.X64GuardHomes

/-! Full static pipeline with dynamic addresses: fixed-home register
allocation (`homeO`), automatic fence placement, and GP-relative
`lea T,[GP+8*a]; mov` lowering. Homes never name `T` or `GP`, so allocated
code is admissible. Native traces interleaved with foreign 64-bit writes to
any physical cell map to one trace of the *original* unallocated, unfenced
source with the same foreign updates (through `view g`). -/
namespace FormLang.Backend.X64.TsoCfg.Gp.Alloc
open Isa Sys.Tso Control.Fence
open TsoRefine (liftQ view)

theorem phys_free (r : Nat) : free (Homes.phys r) = true := by
  unfold Homes.phys homeO
  split <;> decide

theorem assign_clean {i} (ok : Homes.checked i = true) : clean (Homes.assign i) = true := by
  cases i with
  | effect o =>
    cases o with
    | basic b => cases b <;> simp_all [Homes.checked,Homes.assign,clean,phys_free]
    | _ => simp_all [Homes.checked,Homes.assign,clean]
  | _ => simp_all [Homes.checked,Homes.assign,clean,phys_free]

theorem allocate_admitted {s} (ok : Homes.Admitted s) : Admitted (Homes.allocate s) := by
  intro v hv
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hv
  simp only [Homes.allocateCpu,List.all_map]
  apply List.all_eq_true.mpr
  intro i hi
  exact assign_clean (List.all_eq_true.mp (ok u hu) i hi)

/-- Generic erasure of a source-side refinement across `SourceStep` traces. -/
private theorem erase {P : Control.Machine → Control.Machine → Prop}
    {R : Control.Machine → Machine → Prop}
    (step : ∀ {s a b}, P s a → Control.Step a b → ∃ t, SampleStep s t ∧ P t b)
    (foreign : ∀ {s a b : Control.Machine}, P s a → b.cpus = a.cpus → P ⟨s.cpus,b.mem⟩ b)
    {s a as xs} (rel : P s a) (tr : Prefix.Trace SourceStep a as)
    (paired : Prefix.Aligned R as xs) :
    ∃ ss, Prefix.Trace SourceStep s ss ∧
      Prefix.Aligned (fun s x => ∃ a, P s a ∧ R a x) ss xs := by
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
      · obtain ⟨u,move,next⟩ := step rel act
        obtain ⟨ss,path,aligned⟩ := ih next tail
        exact ⟨_,.next (.inl move) path,.cons ⟨_,rel,h⟩ aligned⟩
      · obtain ⟨ss,path,aligned⟩ := ih (foreign rel cpus) tail
        have move : SourceStep s ⟨s.cpus,b.mem⟩ := .inr ⟨rfl,words⟩
        exact ⟨_,.next move path,.cons ⟨_,rel,h⟩ aligned⟩

/-- Observation: original source state, allocated state, fenced state, and
native machine, related by `homeO`, fence projection and `Gp.Related g`. -/
def Observes (g : Nat) (s : Control.Machine) (x : Machine) : Prop :=
  ∃ a, Homes.Related s a ∧ ∃ f, Projects a f ∧ Related g f x

theorem compile_trace {g s m xs} (ok : Homes.Admitted s) (mem : s.mem = view g m)
    (safe : Safe g (transform (Homes.allocate s)))
    (tr : Prefix.Trace EnvStep (compileMachine g (transform (Homes.allocate s)) m) xs) :
    ∃ ss, Prefix.Trace SourceStep s ss ∧ Prefix.Aligned (Observes g) ss xs := by
  obtain ⟨fs,run,native⟩ := Gp.compile_trace
    (Fenced.transform_admitted (allocate_admitted ok)) mem safe tr
  obtain ⟨as,path,fenced⟩ := erase (P := Projects)
    (fun p act => project_step p act)
    (fun {s a b} p cpus => by
      refine ⟨rfl,by simp [cpus,p.length],fun i hs hb => ?_⟩
      have ha : i < a.cpus.length := cpus ▸ hb
      simpa [cpus] using p.cpu i hs ha)
    (initial _) run native
  exact erase (P := Homes.Related)
    (fun rel act => by obtain ⟨t,st,r⟩ := Homes.step rel act; exact ⟨t,.inr st,r⟩)
    (fun {s a b} rel cpus => by
      refine ⟨rfl,by simp [cpus,rel.length],fun i hs hb => ?_⟩
      have ha : i < a.cpus.length := cpus ▸ hb
      simpa [cpus] using rel.cpu i hs ha)
    (Homes.initial ok) path fenced

/-- Memory through `view g`, FIFOs through `liftQ g`, and every homed source
register equals its physical home. -/
theorem observations {g s x} (h : Observes g s x) :
    s.mem = view g x.mem ∧ s.cpus.length = x.cpus.length ∧
    ∀ i (hs : i < s.cpus.length) (hx : i < x.cpus.length),
      x.cpus[i].buf = liftQ g s.cpus[i].buf ∧
      ∀ r q, homeO r = some q → s.cpus[i].regs r = x.cpus[i].regs q := by
  obtain ⟨a,ha,f,hf,hx⟩ := h
  refine ⟨ha.memory.trans (hf.memory.trans hx.mem),
    ha.length.trans (hf.length.trans hx.len),?_⟩
  intro i hs hxi
  have hai : i < a.cpus.length := ha.length ▸ hs
  have hfi : i < f.cpus.length := hf.length ▸ hai
  have ca := ha.cpu i hs hai
  have pa := (hf.cpu i hai hfi).2
  have data : ∀ {u v}, Match g u v → v.buf = liftQ g u.buf ∧ Regs g u.regs v.regs := by
    intro u v m; cases m <;> exact ⟨rfl,by assumption⟩
  obtain ⟨buf,regs⟩ := data (hx.cpu i hfi hxi)
  have fb : f.cpus[i].buf = a.cpus[i].buf := by rw [pa]; rfl
  have fr : f.cpus[i].regs = a.cpus[i].regs := by rw [pa]; rfl
  refine ⟨by rw [buf,fb,ca.buffer],fun r q hr => ?_⟩
  have qf : free q = true := by
    have := phys_free r; simpa [Homes.phys,hr] using this
  rw [ca.regs r q hr,← fr]
  simp [free] at qf
  exact (regs.data q qf.1 qf.2).symm

end FormLang.Backend.X64.TsoCfg.Gp.Alloc
