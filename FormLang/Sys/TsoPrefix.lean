import FormLang.Backend.X64TsoRefine

/-! Synchronized finite observable traces of concurrently lowered x64 bodies.
Unlike endpoint simulation, the witnesses form one coherent source execution.
Every native retirement/flush contributes exactly one sample, including LEA
stutters and prefixes that stop between LEA and MOV. No SC trace claim. -/
namespace FormLang.Sys.Tso.Prefix
open Backend.X64 Backend.X64.TsoRefine

/-- A finite nonempty execution, recording its initial state and every step. -/
inductive Trace {α : Type} (R : α → α → Prop) : α → List α → Prop where
  | stop (x) : Trace R x [x]
  | next {x y ys} : R x y → Trace R y ys → Trace R x (x :: ys)

/-- One globally scheduled native retirement or FIFO flush. -/
def NativeStep (x y : Machine) : Prop :=
  ∃ i, ∃ h : i < x.cpus.length, ∃ u n,
    Local x.cpus[i] x.mem u n ∧ y = ⟨x.cpus.set i u,n⟩

/-- Every finite run in the existing concurrent semantics has a fully sampled
trace ending in its actual final machine. This changes no execution relation. -/
theorem run_samples {x y} (run : Run x y) :
    ∃ pre, Trace NativeStep x (pre ++ [y]) := by
  induction run with
  | refl => exact ⟨[],.stop _⟩
  | @step xs m u n d i hi act _ ih =>
    obtain ⟨pre,tr⟩ := ih
    exact ⟨⟨xs,m⟩::pre,.next ⟨i,hi,u,n,act,rfl⟩ tr⟩

/-- Source sampling keeps native LEA steps as explicit stutters. -/
def SampleStep (c d : Cfg) : Prop := c = d ∨ Step c d

/-- Pointwise relation between equal-length lists. -/
inductive Aligned {α β : Type} (R : α → β → Prop) : List α → List β → Prop where
  | nil : Aligned R [] []
  | cons {a b as bs} : R a b → Aligned R as bs → Aligned R (a::as) (b::bs)

/-- Every right-hand sample has a corresponding left-hand sample. -/
theorem Aligned.right_mem {α β : Type} {R : α → β → Prop} {as bs}
    (h : Aligned R as bs) : ∀ b ∈ bs, ∃ a ∈ as, R a b := by
  induction h with
  | nil => simp
  | @cons a b as bs h _ ih =>
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact ⟨a,by simp,h⟩
    · obtain ⟨w,hw,rel⟩ := ih z hz
      exact ⟨w,by simp [hw],rel⟩

/-- Lift the existing CPU-local theorem to one system step, not a whole run. -/
theorem step_sim {g c x y} (act : NativeStep x y) (rel : Related g c x)
    (ok : ∀ t ∈ c.ths, fits g c.mem t = true) :
    ∃ d, SampleStep c d ∧ Related g d y := by
  obtain ⟨i,hi,u,n,act,rfl⟩ := act
  have hc : i < c.ths.length := rel.len.symm ▸ hi
  have fit := ok _ (List.getElem_mem hc)
  rw [rel.mem] at fit
  obtain ⟨s,event,matchCPU⟩ := local_sim (rel.cpu i hc hi) fit act
  have next : Related g ⟨c.ths.set i s,view g n⟩ ⟨x.cpus.set i u,n⟩ := by
    refine ⟨rfl,by simp [rel.len],?_⟩
    intro j hj hk
    simp only [List.length_set] at hj hk
    by_cases e : i = j
    · subst j; simpa [hj,hk] using matchCPU
    · simp [List.getElem_set_ne e,rel.cpu j hj hk]
  rcases event with ⟨rfl,rfl⟩ | ev
  · have eq : c.ths.set i c.ths[i] = c.ths := by simp
    rw [eq,← rel.mem] at next
    exact ⟨c,.inl rfl,next⟩
  · exact ⟨_,.inr ⟨i,hc,s,_,rel.mem.symm ▸ ev,rfl⟩,next⟩

theorem sample_reach {c d} (h : SampleStep c d) : Reach c d := by
  rcases h with rfl | h
  · exact .refl _
  · exact .step h (.refl _)

private theorem safe_next {g c d} (safe : Safe g c) (h : SampleStep c d) : Safe g d := by
  rcases h with rfl | h
  · exact safe
  · exact fun z hz => safe z (.step h hz)

/-- A single source trace matches *all* native states in order. It has the
same number of samples and at most one real source transition per sample. -/
theorem trace_sim {g c x xs} (run : Trace NativeStep x xs)
    (rel : Related g c x) (safe : Safe g c) :
    ∃ cs, Trace SampleStep c cs ∧ Aligned (Related g) cs xs := by
  induction run generalizing c with
  | stop => exact ⟨[c],.stop c,.cons rel .nil⟩
  | next act _ ih =>
    obtain ⟨d,event,next⟩ := step_sim act rel (safe _ (.refl _))
    obtain ⟨ds,run,pairs⟩ := ih next (safe_next safe event)
    exact ⟨c::ds,.next event run,.cons rel pairs⟩

/-- Public observations: all projected word memory and every allocated source
register on every CPU. Scratch R14, code suffixes and FIFO contents are hidden. -/
structure Observation where
  mem : Nat → Nat
  regs : List (Nat → Option Nat)

def sourceObs (c : Cfg) : Observation :=
  ⟨c.mem,c.ths.map fun t a => (homeO a).map fun _ => t.regs a⟩

def nativeObs (g : Nat) (x : Machine) : Observation :=
  ⟨view g x.mem,x.cpus.map fun u a => (homeO a).map u.regs⟩

theorem observations {g c x} (h : Related g c x) : sourceObs c = nativeObs g x := by
  have regs : (sourceObs c).regs = (nativeObs g x).regs := by
    apply List.ext_getElem
    · simpa [sourceObs,nativeObs] using h.len
    · intro i hi hx
      simp only [sourceObs,nativeObs,List.length_map] at hi hx
      simp only [sourceObs,nativeObs,List.getElem_map]
      funext a
      cases e : homeO a with
      | none => simp
      | some q => simp [← (h.cpu i hi hx).homes.reg e]
  change Observation.mk c.mem _ = Observation.mk (view g x.mem) _
  rw [h.mem]
  exact congrArg (Observation.mk (view g x.mem)) regs

private theorem obs_list {g cs xs} (h : Aligned (Related g) cs xs) :
    cs.map sourceObs = xs.map (nativeObs g) := by
  induction h with
  | nil => rfl
  | cons h _ ih => simp only [List.map_cons,observations h,ih]

/-- Exact equality of finite sampled observation traces, without requiring
finished programs or drained buffers. -/
theorem observable_trace {g c x xs} (run : Trace NativeStep x xs)
    (rel : Related g c x) (safe : Safe g c) :
    ∃ cs, Trace SampleStep c cs ∧
      Aligned (Related g) cs xs ∧ cs.map sourceObs = xs.map (nativeObs g) := by
  obtain ⟨cs,tr,pairs⟩ := trace_sim run rel safe
  exact ⟨cs,tr,pairs,obs_list pairs⟩

/-- Arbitrary predicates on the *whole finite history* transfer, including
cross-sample properties that are not expressible as final-state predicates. -/
theorem history_transfer {g c x xs} (P : List Observation → Prop)
    (source : ∀ cs, Trace SampleStep c cs → P (cs.map sourceObs))
    (run : Trace NativeStep x xs) (rel : Related g c x) (safe : Safe g c) :
    P (xs.map (nativeObs g)) := by
  obtain ⟨cs,tr,_,eq⟩ := observable_trace run rel safe
  exact eq ▸ source cs tr

/-- Every sample of a source trace is reachable from its initial state. -/
theorem trace_reachable {c cs} (run : Trace SampleStep c cs) :
    ∀ d ∈ cs, Reach c d := by
  induction run with
  | stop =>
    intro d hd
    obtain rfl := List.mem_singleton.mp hd
    exact .refl _
  | @next c d ds h _ ih =>
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact .refl _
    · rcases h with rfl | h
      · exact ih z hz
      · exact .step h (ih z hz)

/-- Intermediate-state safety, rather than just final drained postconditions. -/
theorem invariant_transfer {g c x xs} (P : Observation → Prop)
    (source : ∀ d, Reach c d → P (sourceObs d))
    (run : Trace NativeStep x xs) (rel : Related g c x) (safe : Safe g c) :
    ∀ y ∈ xs, P (nativeObs g y) := by
  obtain ⟨cs,tr,pairs,_⟩ := observable_trace run rel safe
  intro y hy
  obtain ⟨d,hd,h⟩ := pairs.right_mem y hy
  rw [← observations h]
  exact source d (trace_reachable tr d hd)

end FormLang.Sys.Tso.Prefix
