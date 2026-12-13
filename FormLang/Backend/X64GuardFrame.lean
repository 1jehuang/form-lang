import FormLang.Backend.X64GuardSetup

/-! Every native access, buffered write and publication stays in the original
fixed-pointer footprint. The region is arbitrary, so it can exclude a peer's
private cells. Memory equality is on TSO cells, not physical page mappings. -/
namespace FormLang.Backend.X64.TsoCfg.Base
open Sys.Tso Control.Fence

/-- Only the input register file determines the region. -/
def Footprint (gp : Nat) (ptr : Mask) (s : Control.Machine) (a : Nat) :=
  ∃ u ∈ s.cpus, ∃ r, ptr r = true ∧ a = gp + 8*u.regs r

private def Within (ptr : Mask) (gp : Nat) (P : Nat → Prop) (s : Control.Machine) :=
  ∀ u ∈ s.cpus, u.image.all (allowed ptr) = true ∧
    ∀ i, ptr i = true → P (gp + 8*u.regs i)

private theorem within_step {ptr gp P s t} (h : Within ptr gp P s) (act : Sample s t) :
    Within ptr gp P t := by
  rcases act with rfl | ⟨j,hj,u,n,step,rfl⟩
  · exact h
  intro v mem
  rcases List.mem_or_eq_of_mem_set mem with old | rfl
  · exact h _ old
  obtain ⟨ok,live⟩ := h _ (List.getElem_mem hj)
  refine ⟨by rw [step.image]; exact ok,?_⟩
  intro i hi
  rw [stable ok step _ hi]
  exact live i hi

private theorem within_trace {ptr gp P s ss} (h : Within ptr gp P s) (path : Prefix.Trace Sample s ss) :
    ∀ t ∈ ss, Within ptr gp P t := by
  induction path with
  | stop => intro t ht; cases List.mem_singleton.mp ht; exact h
  | next step _ ih =>
    intro t ht
    rcases List.mem_cons.mp ht with rfl | rest
    · exact h
    · exact ih (within_step h step) _ rest

def Accesses (P : Nat → Prop) (x : Machine) :=
  ∀ u ∈ x.cpus, ∀ i a, fetch u = some i → operand i = some a → P (u.regs a)

def Queued (P : Nat → Prop) (x : Machine) := ∀ u ∈ x.cpus, ∀ w ∈ u.buf, P w.1

private theorem issued {P : Nat → Prop} {u m v} (act : Retire u m v)
    (prior : ∀ w ∈ u.buf, P w.1)
    (use : ∀ i a, fetch u = some i → operand i = some a → P (u.regs a)) :
    ∀ w ∈ v.buf, P w.1 := by
  cases act with
  | data atPC retired =>
    generalize u.buf = queue at retired prior
    cases retired <;> try exact prior
    intro w hw
    rcases List.mem_append.mp hw with old | last
    · exact prior _ old
    · cases List.mem_singleton.mp last; exact use _ _ atPC rfl
  | _ => exact prior

private theorem step_frame {P x y} (step : Step x y) (access : Accesses P x) (buf : Queued P x) :
    Queued P y ∧ ∀ a, ¬ P a → y.mem a = x.mem a := by
  obtain ⟨i,hi,u,n,act,rfl⟩ := step
  have h := buf _ (List.getElem_mem hi)
  have use := access _ (List.getElem_mem hi)
  suffices (∀ w ∈ u.buf, P w.1) ∧ (∀ a, ¬ P a → n a = x.mem a) by
    refine ⟨?_,this.2⟩
    intro v mem
    rcases List.mem_or_eq_of_mem_set mem with old | rfl
    · exact buf _ old
    · exact this.1
  generalize x.cpus[i] = z at act h use
  cases act with
  | issue r => exact ⟨issued r h use,fun _ _ => rfl⟩
  | flush =>
    refine ⟨fun w hw => h _ (.tail _ hw),?_⟩
    intro a outside
    unfold Isa.upd
    split
    · subst a; exact False.elim (outside (h _ (.head _)))
    · rfl

private theorem all_frames {P x xs} (path : Prefix.Trace Step x xs) (init : Queued P x)
    (access : ∀ y ∈ xs, Accesses P y) :
    ∀ y ∈ xs, Queued P y ∧ ∀ a, ¬P a → y.mem a = x.mem a := by
  induction path with
  | stop => intro y hy; cases List.mem_singleton.mp hy; exact ⟨init,fun _ _ => rfl⟩
  | next step _ ih =>
    obtain ⟨next,frame⟩ := step_frame step (access _ (.head _)) init
    intro y hy
    rcases List.mem_cons.mp hy with rfl | rest
    · exact ⟨init,fun _ _ => rfl⟩
    · obtain ⟨queued,eq⟩ := ih next (fun _ h => access _ (.tail _ h)) _ rest
      exact ⟨queued,fun a ha => (eq a ha).trans (frame a ha)⟩

/-- Native setup and guarded code cannot access, queue or publish a word
outside the region designated by the initial source pointer registers. -/
theorem footprint {gp ptr s m xs code bs} (h : Ready gp ptr s m)
    (ok : emitSetup gp ptr = some bs) (images : Homes.Images s code)
    (empty : ∀ u ∈ s.cpus, u.buf = []) (tr : Prefix.Trace Step (launch gp ptr s m) xs) :
    ∀ y ∈ xs, Accesses (Footprint gp ptr s) y ∧ Queued (Footprint gp ptr s) y ∧
      ∀ a, ¬Footprint gp ptr s a → y.mem a = m a := by
  obtain ⟨_,ss,path,rel,_⟩ := launch_trace h ok images empty tr
  have init : Within ptr gp (Footprint gp ptr s) s :=
    fun u hu => ⟨h.checked u hu,fun r hr => ⟨u,hu,r,hr,rfl⟩⟩
  have accesses (x) (seen : x ∈ xs) : Accesses (Footprint gp ptr s) x := by
    obtain ⟨t,ht,obs⟩ := rel.right_mem x seen
    intro u hu i a fetchAt use
    obtain ⟨j,hx,rfl⟩ := List.mem_iff_getElem.mp hu
    have hj : j < t.cpus.length := (observations obs).2.1.symm ▸ hx
    obtain ⟨r,hr,_,eq,_⟩ := address h.aligned obs j hj hx fetchAt use
    rw [eq]
    exact (within_trace init path t ht _ (List.getElem_mem hj)).2 r hr
  have queues : Queued (Footprint gp ptr s) (launch gp ptr s m) := by
    intro u hu
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hu
    simp [launchCpu,compileCpu,instrument,Homes.allocateCpu,empty v hv]
  exact fun y hy => ⟨accesses y hy,all_frames tr queues accesses y hy⟩

/-- Change only unowned cells. Every observation retains the full CPU state,
including pending stores, control position and flags. -/
def replace (P : Nat → Prop) [DecidablePred P] (other : Nat → Nat) (x : Machine) : Machine :=
  {x with mem := fun a => if P a then x.mem a else other a}

private theorem replay_issue {u m v} (act : Retire u m v) (n : Nat → Nat)
    (same : ∀ i a, fetch u = some i → operand i = some a → m (u.regs a) = n (u.regs a)) :
    Retire u n v := by
  cases act with
  | data atPC retire =>
    refine .data atPC ?_
    generalize u.buf = queue at retire ⊢
    cases retire with
    | load =>
      have eq := same _ _ atPC rfl
      unfold readB
      rw [eq]
      exact .load
    | imm => exact .imm
    | add => exact .add
    | addr => exact .addr
    | store => exact .store
    | fence => exact .fence
  | test h => exact .test h
  | branch h n => exact .branch h n
  | jump h n => exact .jump h n

private theorem replay_step {P : Nat → Prop} [DecidablePred P] {x y : Machine}
    (step : Step x y) (access : Accesses P x) (buf : Queued P x) (other : Nat → Nat) :
    Step (replace P other x) (replace P other y) := by
  obtain ⟨i,hi,u,n,act,rfl⟩ := step
  have h := buf _ (List.getElem_mem hi)
  have use := access _ (List.getElem_mem hi)
  refine ⟨i,hi,u,fun a => if P a then n a else other a,?_,rfl⟩
  change Local x.cpus[i] _ u _
  generalize x.cpus[i] = z at act h use ⊢
  cases act with
  | issue r =>
    apply Local.issue
    apply replay_issue r
    intro j a f op
    exact (ite_eq_left (use j a f op)).symm
  | @flush code pc regs a v tail flag m =>
    have own : P a := h _ (.head _)
    have eq : (fun q => if P q then Isa.upd x.mem a v q else other q) =
        Isa.upd (fun q => if P q then x.mem q else other q) a v := by
      funext q; by_cases e : q = a <;> simp [Isa.upd,e,own]
    rw [eq]; exact .flush

private theorem replay_all {P : Nat → Prop} [DecidablePred P] {x xs}
    (tr : Prefix.Trace Step x xs) (safe : ∀ y ∈ xs, Accesses P y ∧ Queued P y)
    (other : Nat → Nat) : Prefix.Trace Step (replace P other x) (xs.map (replace P other)) := by
  induction tr with
  | stop => exact .stop _
  | next step _ ih =>
    obtain ⟨acc,q⟩ := safe _ (.head _)
    exact .next (replay_step step acc q other) (ih (fun y hy => safe y (.tail _ hy)))

/-- Any replacement outside the initial footprint admits the same native
retirements and flushes, not just the same final shared state. No timing or
cache observations are part of this direct-cell TSO model. -/
theorem replay {gp ptr s m xs code bs} (h : Ready gp ptr s m)
    (ok : emitSetup gp ptr = some bs) (images : Homes.Images s code)
    (empty : ∀ u ∈ s.cpus, u.buf = []) (tr : Prefix.Trace Step (launch gp ptr s m) xs)
    (P : Nat → Prop) [DecidablePred P] (covers : ∀ a, Footprint gp ptr s a → P a)
    (other : Nat → Nat) :
    Prefix.Trace Step (launch gp ptr s (fun a => if P a then m a else other a))
      (xs.map (replace P other)) := by
  have all := footprint h ok images empty tr
  apply replay_all tr _ other
  intro y seen
  obtain ⟨access,queued,_⟩ := all y seen
  exact ⟨fun u hu i a f op => covers _ (access u hu i a f op),
    fun u hu w hw => covers _ (queued u hu w hw)⟩

/-- A paired observation retains control, flags, registers and every queued
write, plus the protected cells. It does not include elapsed time. -/
def SameView (P : Nat → Prop) (x y : Machine) :=
  x.cpus = y.cpus ∧ ∀ a, P a → x.mem a = y.mem a

/-- If two initial memories agree on the pointer region, every native trace
from the first has a pointwise indistinguishable trace from the second. No
source invariant for the second memory is needed for this simulation. -/
theorem noninterference {gp ptr s m xs code bs} (h : Ready gp ptr s m)
    (ok : emitSetup gp ptr = some bs) (images : Homes.Images s code)
    (empty : ∀ u ∈ s.cpus, u.buf = []) (tr : Prefix.Trace Step (launch gp ptr s m) xs)
    (P : Nat → Prop) [DecidablePred P] (covers : ∀ a, Footprint gp ptr s a → P a)
    (other : Nat → Nat) (same : ∀ a, P a → m a = other a) :
    ∃ ys, Prefix.Trace Step (launch gp ptr s other) ys ∧ Prefix.Aligned (SameView P) xs ys := by
  have run := replay h ok images empty tr P covers other
  have eq : (fun a => if P a then m a else other a) = other := by
    funext a; split <;> first | apply same; assumption | rfl
  rw [eq] at run
  refine ⟨_,run,?_⟩
  clear run tr
  induction xs with
  | nil => exact .nil
  | cons x xs ih => exact .cons ⟨rfl,fun a ha => (ite_eq_left ha).symm⟩ ih

/-- Environment steps can arbitrarily overwrite memory outside P, but
cannot touch CPU-local state (including queues) or change protected cells. -/
def Interleaved (P : Nat → Prop) (x y : Machine) := Step x y ∨ SameView P x y

def Stutter (x y : Machine) := x = y ∨ Step x y

private inductive Arrived (start : Machine) : Machine → Prop where
  | initial : Arrived start start
  | next {x y} : Arrived start x → Step x y → Arrived start y

private theorem Arrived.samples {x y} (a : Arrived x y) :
    ∀ {ys}, Prefix.Trace Step y ys → ∃ xs, Prefix.Trace Step x xs ∧ ∀ z ∈ ys, z ∈ xs := by
  induction a with
  | initial => exact fun tr => ⟨_,tr,fun _ h => h⟩
  | next _ step ih =>
    intro ys tr
    obtain ⟨xs,run,mem⟩ := ih (.next step tr)
    exact ⟨xs,run,fun z hz => mem z (.tail _ hz)⟩

private theorem same_replace {P : Nat → Prop} [DecidablePred P] {x y}
    (same : SameView P x y) (m : Nat → Nat) : replace P m x = replace P m y := by
  unfold replace
  rw [same.1]
  congr 1
  funext a
  split
  · exact same.2 a ‹_›
  · rfl

private theorem erase_external {P : Nat → Prop} [DecidablePred P] {start x xs}
    (bound : ∀ y, Arrived start y → Accesses P y ∧ Queued P y)
    (m : Nat → Nat) (entered : Arrived start (replace P m x))
    (run : Prefix.Trace (Interleaved P) x xs) :
    Prefix.Trace Stutter (replace P m x) (xs.map (replace P m)) ∧
    ∀ y ∈ xs, Accesses P y ∧ Queued P y := by
  induction run with
  | @stop x => exact ⟨.stop _,fun y hy => by cases List.mem_singleton.mp hy; exact bound (replace P m x) entered⟩
  | @next x y ys step _ ih =>
    have current : Accesses P x ∧ Queued P x := bound (replace P m x) entered
    have move : Stutter (replace P m x) (replace P m y) := by
      rcases step with issue | env
      · exact .inr (replay_step issue current.1 current.2 m)
      · exact .inl (same_replace env m)
    have reached : Arrived start (replace P m y) := by
      rcases move with eq | event
      · exact eq ▸ entered
      · exact .next entered event
    obtain ⟨tail,safe⟩ := ih reached
    refine ⟨.next move tail,?_⟩
    intro z hz
    rcases List.mem_cons.mp hz with rfl | later
    · exact current
    · exact safe z later

/-- Arbitrarily many foreign writes may intervene between any two native
retirements, including TEST and JZ or a store and its flush. Resetting only
the unprotected memory to its initial values recovers one coherent native
trace with possible stutters. All local accesses and FIFO entries remain
confined in the original interleaved trace, not just in its projection. -/
theorem interference {gp ptr s m xs code bs} (h : Ready gp ptr s m)
    (ok : emitSetup gp ptr = some bs) (images : Homes.Images s code)
    (empty : ∀ u ∈ s.cpus, u.buf = []) (P : Nat → Prop) [DecidablePred P]
    (covers : ∀ a, Footprint gp ptr s a → P a)
    (run : Prefix.Trace (Interleaved P) (launch gp ptr s m) xs) :
    Prefix.Trace Stutter (launch gp ptr s m) (xs.map (replace P m)) ∧
    ∀ y ∈ xs, Accesses P y ∧ Queued P y := by
  have start : replace P m (launch gp ptr s m) = launch gp ptr s m := by simp [replace,launch]
  have bound (y) (a : Arrived (launch gp ptr s m) y) : Accesses P y ∧ Queued P y := by
    obtain ⟨_,path,seen⟩ := a.samples (.stop _)
    obtain ⟨use,q,_⟩ := footprint h ok images empty path y (seen y (.head _))
    exact ⟨fun u hu i r f op => covers _ (use u hu i r f op),
      fun u hu w hw => covers _ (q u hu w hw)⟩
  have result := erase_external bound m (by rw [start]; exact .initial) run
  rwa [start] at result

end FormLang.Backend.X64.TsoCfg.Base
