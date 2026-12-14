import FormLang.Backend.X64GuardFrame

/-! Address confinement under arbitrary concurrent memory updates, including
writes by a foreign CPU to the very cells the native code shares. Unlike
`Base.interference`, nothing is assumed about which cells the environment
changes, so no value-level simulation is possible. The argument is purely
syntactic: memory operands name pinned registers and no retirement writes one,
so every address is fixed by the initial register file whatever loads return. -/
namespace FormLang.Backend.X64.TsoCfg.Base.Shared
open Sys.Tso Control.Fence

/-- Register written by a retirable data instruction. -/
def dest : XInstr → Option Nat
  | .movI d _ | .lea d _ _ | .leaS d _ _ | .ld d _ => some d
  | _ => none

/-- Every memory operand is pinned and no destination is pinned. -/
def Pinned (A : Nat → Prop) (img : List XInstr) : Prop :=
  ∀ i ∈ img, (∀ d, dest i = some d → ¬A d) ∧ (∀ a, Base.operand i = some a → A a)

def pinned (A : Nat → Bool) (img : List XInstr) : Bool :=
  img.all fun i =>
    (match dest i with | some d => !A d | none => true) &&
    (match Base.operand i with | some a => A a | none => true)

theorem pinned_iff (A : Nat → Bool) (img : List XInstr) :
    pinned A img = true ↔ Pinned (fun a => A a = true) img := by
  unfold pinned Pinned
  rw [List.all_eq_true]
  refine forall_congr' fun i => forall_congr' fun _ => ?_
  cases hd : dest i <;> cases ho : Base.operand i <;> simp

/-- A foreign agent may change any memory cell, shared or not, but no CPU
state. This covers a peer CPU whose flushes reach memory at arbitrary times. -/
def Foreign (x y : Machine) : Prop := y.cpus = x.cpus

def Shared (x y : Machine) : Prop := Step x y ∨ Foreign x y

/-- Addresses reachable from the pinned registers of the initial CPUs. -/
def Cells (A : Nat → Prop) (x : Machine) (v : Nat) : Prop :=
  ∃ u ∈ x.cpus, ∃ a, A a ∧ v = u.regs a

def Inv (A : Nat → Prop) (Q : Nat → Prop) (x : Machine) : Prop :=
  ∀ u ∈ x.cpus, Pinned A u.image ∧ (∀ a, A a → Q (u.regs a)) ∧ ∀ w ∈ u.buf, Q w.1

private theorem fetch_mem {u : Cpu} {i} (h : fetch u = some i) : i ∈ u.image := by
  unfold fetch fetchX at h
  split at h
  · exact List.mem_of_getElem? h
  · cases h

private theorem retire_inv {A Q : Nat → Prop} {u m v} (act : Retire u m v)
    (pin : Pinned A u.image) (regs : ∀ a, A a → Q (u.regs a)) (buf : ∀ w ∈ u.buf, Q w.1) :
    Pinned A v.image ∧ (∀ a, A a → Q (v.regs a)) ∧ ∀ w ∈ v.buf, Q w.1 := by
  rw [act.image]
  refine ⟨pin,?_⟩
  cases act with
  | @data i _ _ atPC retired =>
    obtain ⟨keep,use⟩ := pin i (fetch_mem atPC)
    generalize hq : u.buf = queue at retired buf
    cases retired with
    | imm => exact ⟨fun a ha => by
        simp only [Isa.upd]; split
        · subst a; exact absurd ha (keep _ rfl)
        · exact regs a ha, buf⟩
    | add => exact ⟨fun a ha => by
        simp only [Isa.upd]; split
        · subst a; exact absurd ha (keep _ rfl)
        · exact regs a ha, buf⟩
    | addr => exact ⟨fun a ha => by
        simp only [Isa.upd]; split
        · subst a; exact absurd ha (keep _ rfl)
        · exact regs a ha, buf⟩
    | load => exact ⟨fun a ha => by
        simp only [Isa.upd]; split
        · subst a; exact absurd ha (keep _ rfl)
        · exact regs a ha, buf⟩
    | store =>
      refine ⟨regs,fun w hw => ?_⟩
      rcases List.mem_append.mp hw with old | last
      · exact buf _ old
      · cases List.mem_singleton.mp last; exact regs _ (use _ rfl)
    | fence => exact ⟨regs,buf⟩
  | test => exact ⟨regs,buf⟩
  | branch => exact ⟨regs,buf⟩
  | jump => exact ⟨regs,buf⟩

private theorem step_inv {A Q : Nat → Prop} {x y} (h : Inv A Q x) (step : Shared x y) :
    Inv A Q y := by
  rcases step with ⟨i,hi,u,n,act,rfl⟩ | env
  · intro v mem
    rcases List.mem_or_eq_of_mem_set mem with old | rfl
    · exact h _ old
    obtain ⟨pin,regs,buf⟩ := h _ (List.getElem_mem hi)
    generalize x.cpus[i] = z at act pin regs buf
    cases act with
    | issue r => exact retire_inv r pin regs buf
    | flush => exact ⟨pin,regs,fun w hw => buf w (.tail _ hw)⟩
  · intro u hu
    exact h u (env ▸ hu)

private theorem trace_inv {A Q : Nat → Prop} {x xs} (init : Inv A Q x)
    (run : Prefix.Trace Shared x xs) : ∀ y ∈ xs, Inv A Q y := by
  induction run with
  | stop => intro y hy; cases List.mem_singleton.mp hy; exact init
  | next step _ ih =>
    intro y hy
    rcases List.mem_cons.mp hy with rfl | rest
    · exact init
    · exact ih (step_inv init step) y rest

/-- Under any interleaving of native retirements, flushes and foreign memory
writes to arbitrary cells, every native memory operand and every queued write
stays within the cells named by the initial pinned registers. -/
theorem confined {A : Nat → Prop} {x xs} (pin : ∀ u ∈ x.cpus, Pinned A u.image)
    (empty : ∀ u ∈ x.cpus, ∀ w ∈ u.buf, Cells A x w.1)
    (run : Prefix.Trace Shared x xs) :
    ∀ y ∈ xs, Base.Accesses (Cells A x) y ∧ Base.Queued (Cells A x) y := by
  have init : Inv A (Cells A x) x :=
    fun u hu => ⟨pin u hu,fun a ha => ⟨u,hu,a,ha,rfl⟩,empty u hu⟩
  suffices all : ∀ y ∈ xs, Inv A (Cells A x) y by
    intro y hy
    have inv := all y hy
    refine ⟨fun u hu i a f op => ?_,fun u hu w hw => (inv u hu).2.2 w hw⟩
    obtain ⟨p,regs,_⟩ := inv u hu
    exact regs a ((p i (fetch_mem f)).2 a op)
  exact trace_inv init run

/-- Native steps never publish outside the confined cells, so in any shared
interleaving an unconfined cell differs from its prior value only through a
foreign step. -/
theorem native_frame {P : Nat → Prop} {x y} (step : Step x y)
    (queued : Base.Queued P x) (a : Nat) (out : ¬P a) :
    y.mem a = x.mem a := by
  obtain ⟨i,hi,u,n,act,rfl⟩ := step
  have buf := queued _ (List.getElem_mem hi)
  generalize x.cpus[i] = z at act buf
  cases act with
  | issue => rfl
  | flush =>
    show (if a = _ then _ else _) = _
    split
    · subst a; exact absurd (buf _ (.head _)) out
    · rfl

/-! ## Launched images -/


private theorem block_cases {p k i x} (hx : x ∈ block p k i) :
    (∃ o, i = .effect o ∧ x = effectCode o) ∨ (dest x = none ∧ Base.operand x = none) := by
  cases i with
  | effect o => exact .inl ⟨o,rfl,List.mem_singleton.mp hx⟩
  | branchZero r t =>
    simp only [block,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl <;> exact .inr ⟨rfl,rfl⟩
  | jump t => cases List.mem_singleton.mp hx; exact .inr ⟨rfl,rfl⟩

private theorem lower_cases {p k q x} (hx : x ∈ lowerFrom p k q) :
    (∃ o, Control.Instr.effect o ∈ q ∧ x = effectCode o) ∨
      (dest x = none ∧ Base.operand x = none) := by
  induction q generalizing k with
  | nil => cases hx
  | cons i q ih =>
    rcases List.mem_append.mp hx with here | later
    · rcases block_cases here with ⟨o,rfl,eq⟩ | none
      · exact .inl ⟨o,.head _,eq⟩
      · exact .inr none
    · rcases ih later with ⟨o,mem,eq⟩ | none
      · exact .inl ⟨o,.tail _ mem,eq⟩
      · exact .inr none


private theorem place_effect {q : List Control.Instr} {o} (h : Control.Instr.effect o ∈ place q) :
    o = .mfence ∨ Control.Instr.effect o ∈ q := by
  obtain ⟨k,hk,eq⟩ := List.mem_iff_getElem.mp h
  obtain ⟨i,hi,⟨_,e⟩ | ⟨_,e⟩⟩ := slots (List.getElem?_eq_some_iff.mpr ⟨hk,eq⟩)
  · split at e
    · cases e; exact .inl rfl
    · cases e
  · cases hp : q[i] with
    | effect o' => rw [hp] at e; cases e; exact .inr (hp ▸ List.getElem_mem hi)
    | branchZero => rw [hp] at e; cases e
    | jump => rw [hp] at e; cases e

/-- Physical homes of the source pointer registers. -/
def PtrHomes (ptr : Mask) (a : Nat) : Prop := ∃ r, ptr r = true ∧ homeO r = some a

private theorem home_phys {r} (h : (homeO r).isSome) : homeO r = some (Homes.phys r) := by
  cases e : homeO r <;> simp_all [Homes.phys]

private theorem source_pinned {ptr : Mask} {p : List Control.Instr}
    (valid : p.all (Base.allowed ptr)) (checked : p.all Homes.checked) :
    Pinned (PtrHomes ptr) (lower (place (p.map Homes.assign))) := by
  intro x hx
  rcases lower_cases hx with ⟨o,mem,rfl⟩ | ⟨d,op⟩
  · rcases place_effect mem with rfl | mem
    · exact ⟨fun _ h => (by simp [effectCode,dest] at h),fun _ h => (by simp [effectCode,operand] at h)⟩
    obtain ⟨z,hz,eq⟩ := List.mem_map.mp mem
    have ok := List.all_eq_true.mp valid z hz
    have home := List.all_eq_true.mp checked z hz
    have off {d} (hd : (homeO d).isSome) (np : ptr d = false) : ¬ PtrHomes ptr (Homes.phys d) := by
      rintro ⟨r,pr,hr⟩
      cases homeO_inj hr (home_phys hd)
      simp [pr] at np
    cases z with
    | effect o' =>
      cases o' with
      | basic b =>
        cases b <;> simp only [Homes.assign,Control.Instr.effect.injEq] at eq <;> subst eq <;>
          simp only [allowed,Homes.checked,Bool.and_eq_true,Bool.not_eq_true'] at ok home <;>
          refine ⟨fun d hd => ?_,fun a ha => ?_⟩ <;>
          (try simp only [effectCode,dest,reduceCtorEq,Option.some.injEq] at hd) <;>
          (try simp only [effectCode,operand,reduceCtorEq,Option.some.injEq] at ha) <;>
          (try subst hd) <;> (try subst ha) <;>
          first
            | exact off home ok
            | exact off home.1 ok.2
            | exact ⟨_,ok.1,home_phys home.2⟩
            | exact ⟨_,ok.1,home_phys home.1⟩
            | simp at ok
      | _ =>
        simp only [Homes.assign,Control.Instr.effect.injEq] at eq
        subst eq
        exact ⟨fun _ h => (by simp [effectCode,dest] at h),
          fun _ h => (by simp [effectCode,operand] at h)⟩
    | branchZero => simp [Homes.assign] at eq
    | jump => simp [Homes.assign] at eq
  · exact ⟨fun _ h => (by rw [d] at h; cases h),fun _ h => (by rw [op] at h; cases h)⟩

private theorem init_home (f : Nat → Nat) {r q} (h : homeO r = some q) :
    Homes.initRegs f q = f r := by
  unfold homeO at h
  split at h <;> cases h <;> rfl

/-- Launched guarded CFG code keeps its fixed-pointer footprint even when
other agents write shared cells, including the cells it loads and stores, at
any point. Values may differ arbitrarily from any source execution. -/
theorem launch_confined {gp ptr s m xs code} (h : Base.Ready gp ptr s m)
    (images : Homes.Images s code) (empty : ∀ u ∈ s.cpus, u.buf = [])
    (run : Prefix.Trace Shared (launch gp ptr s m) xs) :
    ∀ y ∈ xs, Base.Accesses (Base.Footprint gp ptr s) y ∧
      Base.Queued (Base.Footprint gp ptr s) y := by
  have admitted := images.admitted
  have pin : ∀ u ∈ (launch gp ptr s m).cpus, Pinned (PtrHomes ptr) u.image := by
    intro u hu
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hu
    exact source_pinned (h.checked v hv) (admitted v hv)
  have init : ∀ u ∈ (launch gp ptr s m).cpus, ∀ w ∈ u.buf, Cells (PtrHomes ptr) (launch gp ptr s m) w.1 := by
    intro u hu w hw
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hu
    simp [launchCpu,compileCpu,instrument,Homes.allocateCpu,empty v hv] at hw
  have sub : ∀ a, Cells (PtrHomes ptr) (launch gp ptr s m) a → Base.Footprint gp ptr s a := by
    rintro a ⟨u,hu,q,⟨r,pr,hr⟩,rfl⟩
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hu
    obtain ⟨regs,_⟩ := setup_run h v hv (flags (Homes.initRegs v.regs) false) rfl
    refine ⟨v,hv,r,pr,?_⟩
    simp only [launchCpu]
    rw [regs,init_home _ hr]
    simp [file,pr,TsoRefine.va]
  intro y hy
  obtain ⟨acc,q⟩ := confined pin init run y hy
  exact ⟨fun u hu i a f op => sub _ (acc u hu i a f op),fun u hu w hw => sub _ (q u hu w hw)⟩

end FormLang.Backend.X64.TsoCfg.Base.Shared
