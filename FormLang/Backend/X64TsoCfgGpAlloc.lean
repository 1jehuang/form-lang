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

/-- Every state of a trace from `f0` is related to some state of a trace
from `s0`, for any source refinement that tracks steps and foreign writes. -/
private theorem reach {P : Control.Machine → Control.Machine → Prop}
    (step : ∀ {s a b}, P s a → Control.Step a b → ∃ t, SampleStep s t ∧ P t b)
    (foreign : ∀ {s a b : Control.Machine}, P s a → b.cpus = a.cpus → P ⟨s.cpus,b.mem⟩ b)
    {a as} (tr : Prefix.Trace SourceStep a as) :
    ∀ {s}, P s a → ∀ d ∈ as, ∃ cs, Prefix.Trace SourceStep s cs ∧ ∃ c ∈ cs, P c d := by
  induction tr with
  | stop => intro s rel d hd; cases List.mem_singleton.mp hd
            exact ⟨_,.stop _,_,List.mem_singleton_self _,rel⟩
  | @next a b bs event _ ih =>
    intro s rel d hd
    rcases List.mem_cons.mp hd with rfl | hd
    · exact ⟨_,.stop _,_,List.mem_singleton_self _,rel⟩
    rcases event with (rfl | act) | ⟨cpus,words⟩
    · obtain ⟨cs,path,c,hc,r⟩ := ih rel d hd
      exact ⟨_,.next (.inl (.inl rfl)) path,c,List.mem_cons_of_mem _ hc,r⟩
    · obtain ⟨u,move,next⟩ := step rel act
      obtain ⟨cs,path,c,hc,r⟩ := ih next d hd
      exact ⟨_,.next (.inl move) path,c,List.mem_cons_of_mem _ hc,r⟩
    · obtain ⟨cs,path,c,hc,r⟩ := ih (foreign rel cpus) d hd
      have move : SourceStep s ⟨s.cpus,b.mem⟩ := .inr ⟨rfl,words⟩
      exact ⟨_,.next move path,c,List.mem_cons_of_mem _ hc,r⟩

private theorem fits_assign {g o r v b m} (ok : Homes.checked (.effect o) = true)
    (h : Homes.RelatedRegs r v) (fit : Supported o ∧ EffectFits g o r b m) {o'}
    (eq : Homes.assign (.effect o) = .effect o') : Supported o' ∧ EffectFits g o' v b m := by
  cases o with
  | basic ins =>
    cases ins <;> simp [Homes.checked] at ok <;> cases eq
    · exact fit
    · simpa [Supported,EffectFits,← Homes.same h ok.1.2,← Homes.same h ok.2] using fit
    · simpa [Supported,EffectFits,← Homes.same h ok.2] using fit
    · simpa [Supported,EffectFits,← Homes.same h ok.1,← Homes.same h ok.2] using fit
    · exact fit
  | mfence => cases eq; exact fit
  | _ => simp [Homes.checked] at ok

/-- An effect at the current fenced PC is either an inserted drain or
the checked, assigned effect at the original source PC. -/
theorem effect_site {s a f : Control.Cpu} {o} (ca : Homes.CpuRel s a)
    (img : f.image = place a.image) (pa : a = Control.Fence.erase a.image f)
    (ho : f.image[f.pc]? = some (.effect o)) :
    o = .mfence ∨ ∃ so, s.image[s.pc]? = some (.effect so) ∧
      Homes.checked (.effect so) ∧ Homes.assign (.effect so) = .effect o := by
  rw [img] at ho
  obtain ⟨i,hi,⟨k,eq⟩ | ⟨k,eq⟩⟩ := slots ho
  · split at eq <;> cases eq; exact .inl rfl
  · have apc : a.pc = i := by rw [pa]; simp [Control.Fence.erase,k]; omega
    cases h : a.image[i] with
    | effect o' =>
      rw [h,relocate] at eq; cases eq
      have at_a : a.image[a.pc]? = some (.effect o) := by
        rw [apc,List.getElem?_eq_getElem hi,h]
      rw [ca.code,List.getElem?_map,ca.pc] at at_a
      obtain ⟨si,fetch,eqs⟩ := Option.map_eq_some_iff.mp at_a
      have ok := List.all_eq_true.mp ca.valid si (List.mem_of_getElem? fetch)
      cases si with
      | effect so => exact .inr ⟨so,fetch,ok,eqs⟩
      | _ => cases eqs
    | _ => rw [h,relocate] at eq; cases eq

private theorem fits_cpu {g : Nat} {s a f : Control.Cpu} {m} (ca : Homes.CpuRel s a)
    (img : f.image = place a.image) (pa : a = Control.Fence.erase a.image f)
    (fit : Fits g s m) : Fits g f m := by
  intro o ho
  rcases effect_site ca img pa ho with rfl | ⟨so,fetch,ok,eqs⟩
  · exact ⟨trivial,trivial⟩
  · have ar : a.regs = f.regs := by rw [pa]; rfl
    have ab : a.buf = f.buf := by rw [pa]; rfl
    rw [← ar,← ab,ca.buffer]
    exact fits_assign ok ca.regs (fit so fetch) eqs

/-- `Safe` for the allocated, fenced program follows from `Safe` for the
original source: fence slots are trivially fit, and each relocated payload
reads the same values through `homeO`. -/
theorem safe_lift {g s} (ok : Homes.Admitted s) (safe : Safe g s) :
    Safe g (transform (Homes.allocate s)) := by
  intro fs run f hf
  obtain ⟨as,path,a,ha,pa⟩ := reach (P := Projects) (fun p act => project_step p act)
    (fun {s a b} p cpus => by
      refine ⟨rfl,by simp [cpus,p.length],fun i hs hb => ?_⟩
      have ha : i < a.cpus.length := cpus ▸ hb
      simpa [cpus] using p.cpu i hs ha)
    run (initial _) f hf
  obtain ⟨ss,src,c,hc,rc⟩ := reach (P := Homes.Related)
    (fun rel act => by obtain ⟨t,st,r⟩ := Homes.step rel act; exact ⟨t,.inr st,r⟩)
    (fun {s a b} rel cpus => by
      refine ⟨rfl,by simp [cpus,rel.length],fun i hs hb => ?_⟩
      have ha : i < a.cpus.length := cpus ▸ hb
      simpa [cpus] using rel.cpu i hs ha)
    path (Homes.initial ok) a ha
  intro t ht
  obtain ⟨i,hfi,rfl⟩ := List.mem_iff_getElem.mp ht
  have hai : i < a.cpus.length := pa.length ▸ hfi
  have hci : i < c.cpus.length := rc.length ▸ hai
  have fit := safe ss src c hc _ (List.getElem_mem hci)
  obtain ⟨img,er⟩ := pa.cpu i hai hfi
  rw [← pa.memory,← rc.memory]
  exact fits_cpu (rc.cpu i hci hai) img er fit

/-- End-to-end with the numeric obligation stated on the original source. -/
theorem compile_trace_src {g s m xs} (ok : Homes.Admitted s) (mem : s.mem = view g m)
    (safe : Safe g s)
    (tr : Prefix.Trace EnvStep (compileMachine g (transform (Homes.allocate s)) m) xs) :
    ∃ ss, Prefix.Trace SourceStep s ss ∧ Prefix.Aligned (Observes g) ss xs :=
  compile_trace ok mem (safe_lift ok safe) tr

end FormLang.Backend.X64.TsoCfg.Gp.Alloc
