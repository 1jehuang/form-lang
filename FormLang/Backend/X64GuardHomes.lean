import FormLang.Backend.X64GuardBytes

/-! Fixed-home register allocation before static CFG guard insertion. Memory
addresses remain direct TSO cells, not GP-relative word indices. A checked
program must have a home for every operand, including branch tests. -/
namespace FormLang.Backend.X64.TsoCfg.Homes
open Sys.Tso Control.Fence

def phys (r : Nat) := (homeO r).getD 16

def checked : Control.Instr → Bool
  | .effect (.basic (.li d _)) | .branchZero d _ => (homeO d).isSome
  | .effect (.basic (.ld d a)) | .effect (.basic (.st d a)) =>
    (homeO d).isSome && (homeO a).isSome
  | .effect (.basic (.add d a b)) => (homeO d).isSome && (homeO a).isSome && (homeO b).isSome
  | .effect (.basic .fence) | .effect .mfence | .jump _ => true
  | _ => false

def assign : Control.Instr → Control.Instr
  | .effect (.basic (.li d v)) => .effect (.basic (.li (phys d) v))
  | .effect (.basic (.ld d a)) => .effect (.basic (.ld (phys d) (phys a)))
  | .effect (.basic (.st a v)) => .effect (.basic (.st (phys a) (phys v)))
  | .effect (.basic (.add d a b)) => .effect (.basic (.add (phys d) (phys a) (phys b)))
  | .branchZero r t => .branchZero (phys r) t
  | i => i

def emit (p : List Control.Instr) : Option (List UInt8) :=
  if p.all checked then GuardTrace.emit (p.map assign) else none

def RelatedRegs (r v : Nat → Nat) : Prop := ∀ a q, homeO a = some q → r a = v q

private theorem same {r v} (h : RelatedRegs r v) {a} (ok : (homeO a).isSome) :
    r a = v (phys a) := by
  cases ha : homeO a with
  | none => simp [ha] at ok
  | some q => simpa [phys,ha] using h _ _ ha

private theorem update {r v} (h : RelatedRegs r v) {d} (ok : (homeO d).isSome) (w : Nat) :
    RelatedRegs (Isa.upd r d w) (Isa.upd v (phys d) w) := by
  intro a q ha
  have hd : homeO d = some (phys d) := by cases e : homeO d <;> simp_all [phys]
  by_cases eq : a = d
  · subst a; rw [ha] at hd; simp [Isa.upd,Option.some.inj hd]
  · have ne : q ≠ phys d := by intro e; rw [e] at ha; exact eq (homeO_inj ha hd)
    simp [Isa.upd,eq,ne,h _ _ ha]

structure CpuRel (s a : Control.Cpu) : Prop where
  code : a.image = s.image.map assign
  valid : s.image.all checked
  pc : a.pc = s.pc
  regs : RelatedRegs s.regs a.regs
  buffer : a.buf = s.buf

private theorem effect {o op r v b m v' b' n} (ok : checked (.effect o))
    (eq : assign (.effect o) = .effect op) (h : RelatedRegs r v)
    (act : Sys.Tso.exec1 op v b m = some (v',b',n)) :
    ∃ r', Sys.Tso.exec1 o r b m = some (r',b',n) ∧ RelatedRegs r' v' := by
  cases o with
  | basic ins =>
    cases ins <;> simp [checked] at ok <;> cases eq
    · cases act; exact ⟨_,rfl,update h ok _⟩
    · cases act
      simp only [Sys.Tso.exec1,same h ok.1.2,same h ok.2]
      exact ⟨_,rfl,update h ok.1.1 _⟩
    · cases act
      simp only [Sys.Tso.exec1,same h ok.2]
      exact ⟨_,rfl,update h ok.1 _⟩
    · cases act
      simp only [Sys.Tso.exec1,same h ok.1,same h ok.2]
      exact ⟨_,rfl,h⟩
    · cases b <;> cases act; exact ⟨_,rfl,h⟩
  | mfence => cases eq; cases b <;> cases act; exact ⟨_,rfl,h⟩
  | _ => contradiction

private theorem local_step {s a m v n} (rel : CpuRel s a) (act : Control.Local a m v n) :
    ∃ u, Control.Local s m u n ∧ CpuRel u v := by
  rcases s with ⟨p,pc,r,b⟩
  rcases a with ⟨code,k,f,q⟩
  obtain ⟨e,valid,ek,h,eb⟩ := rel
  dsimp only at e valid ek h eb
  subst code k q
  cases act with
  | effect atPC exec =>
    rw [List.getElem?_map] at atPC
    obtain ⟨i,fetch,eq⟩ := Option.map_eq_some_iff.mp atPC
    have ok := List.all_eq_true.mp valid i (List.mem_of_getElem? fetch)
    cases i with
    | effect o =>
      obtain ⟨r',run,reg⟩ := effect ok eq h exec
      exact ⟨_,.effect fetch run,rfl,valid,rfl,reg,rfl⟩
    | _ => cases eq
  | branch atPC =>
    rw [List.getElem?_map] at atPC
    obtain ⟨i,fetch,eq⟩ := Option.map_eq_some_iff.mp atPC
    have ok := List.all_eq_true.mp valid i (List.mem_of_getElem? fetch)
    cases i with
    | branchZero a t =>
      cases eq
      refine ⟨_,.branch fetch,rfl,valid,?_,h,rfl⟩
      simp only [same h (a := a) ok]
    | jump => cases eq
    | effect o => cases o with
      | basic i => cases i <;> cases eq
      | _ => cases eq
  | jump atPC =>
    rw [List.getElem?_map] at atPC
    obtain ⟨i,fetch,eq⟩ := Option.map_eq_some_iff.mp atPC
    cases i with
    | jump => cases eq; exact ⟨_,.jump fetch,rfl,valid,rfl,h,rfl⟩
    | branchZero => cases eq
    | effect o => cases o with
      | basic i => cases i <;> cases eq
      | _ => cases eq
  | flush => exact ⟨_,.flush,rfl,valid,rfl,h,rfl⟩

structure Related (s a : Control.Machine) : Prop where
  memory : s.mem = a.mem
  length : s.cpus.length = a.cpus.length
  cpu : ∀ i (hs : i < s.cpus.length) (ha : i < a.cpus.length), CpuRel s.cpus[i] a.cpus[i]

theorem step {s a b} (rel : Related s a) (act : Control.Step a b) :
    ∃ t, Control.Step s t ∧ Related t b := by
  obtain ⟨i,hi,v,n,act,rfl⟩ := act
  have hs : i < s.cpus.length := rel.length.symm ▸ hi
  obtain ⟨u,run,post⟩ := local_step (rel.cpu i hs hi) act
  rw [← rel.memory] at run
  refine ⟨_,⟨i,hs,u,n,run,rfl⟩,rfl,by simp [rel.length],?_⟩
  intro j hj hk
  simp only [List.length_set] at hj hk
  by_cases eq : i = j
  · subst j; simpa [hj,hk] using post
  · simpa only [List.getElem_set_ne eq] using rel.cpu j hj hk

/-- Register initialization uses the backend's partial `homeO`, not a second
mapping table. Unused hardware registers start at zero. -/
def initRegs (f : Nat → Nat) (q : Nat) : Nat :=
  match (List.range 22).find? (fun i => homeO i == some q) with
  | some r => f r
  | none => 0

private theorem register_init (f : Nat → Nat) : RelatedRegs f (initRegs f) := by
  intro a q h
  unfold homeO at h
  split at h <;> cases h <;> rfl

def allocateCpu (u : Control.Cpu) : Control.Cpu :=
  {u with image := u.image.map assign, regs := initRegs u.regs}

def allocate (s : Control.Machine) : Control.Machine := {s with cpus := s.cpus.map allocateCpu}

def Admitted (s : Control.Machine) : Prop := ∀ u ∈ s.cpus, u.image.all checked = true

theorem initial {s} (ok : Admitted s) : Related s (allocate s) := by
  refine ⟨rfl,by simp [allocate],?_⟩
  intro i hs ha
  simp only [allocate,List.getElem_map]
  exact ⟨rfl,ok _ (List.getElem_mem hs),rfl,register_init _,rfl⟩

theorem allocated_inv {s} (inv : WordInv s) : WordInv (allocate s) := by
  refine ⟨inv.1,?_⟩
  intro v hv
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hv
  obtain ⟨code,reg,buf⟩ := inv.2 u hu
  refine ⟨?_,?_,buf⟩
  · intro o ho
    obtain ⟨i,hi,eq⟩ := List.mem_map.mp ho
    cases i with
    | effect a =>
      have valid := code a hi
      cases a with
      | basic b => cases b <;> cases eq <;> exact valid
      | _ => cases eq; exact valid
    | _ => cases eq
  · intro q
    simp only [allocateCpu,initRegs]
    split <;> first | exact reg _ | exact (by decide : 0 < W64)

/-- The intermediate state relates physical register names, guard slots and
native instruction phases to the original unallocated source PC. -/
def Observes (s : Control.Machine) (x : Machine) : Prop :=
  ∃ a, Related s a ∧ GuardTrace.Observes a x

private theorem unmap {s a as xs} (rel : Related s a) (tr : Prefix.Trace Sample a as)
    (paired : Prefix.Aligned GuardTrace.Observes as xs) :
    ∃ ss, Prefix.Trace Sample s ss ∧ Prefix.Aligned Observes ss xs := by
  induction tr generalizing s xs with
  | stop =>
    cases paired with
    | cons h tail => cases tail; exact ⟨_,.stop _,.cons ⟨_,rel,h⟩ .nil⟩
  | next event _ ih =>
    cases paired with
    | cons h tail =>
      rcases event with rfl | event
      · obtain ⟨ss,path,aligned⟩ := ih rel tail
        exact ⟨_,.next (.inl rfl) path,.cons ⟨_,rel,h⟩ aligned⟩
      · obtain ⟨u,move,next⟩ := step rel event
        obtain ⟨ss,path,aligned⟩ := ih next tail
        exact ⟨_,.next (.inr move) path,.cons ⟨_,rel,h⟩ aligned⟩

theorem compile_trace_words {s xs} (tr : Prefix.Trace Step (compileMachine (transform (allocate s))) xs)
    (ok : Admitted s) (inv : WordInv s) :
    ∃ ss, Prefix.Trace Sample s ss ∧ Prefix.Aligned Observes ss xs := by
  obtain ⟨_,path,aligned⟩ := GuardTrace.compile_trace_words tr (allocated_inv inv)
  exact unmap (initial ok) path aligned

theorem compile_trace {s xs} (tr : Prefix.Trace Step (compileMachine (transform (allocate s))) xs)
    (ok : Admitted s) (inv : Control.Inv s) :
    ∃ ss, Prefix.Trace Sample s ss ∧ Prefix.Aligned Observes ss xs :=
  compile_trace_words tr ok (of_boolean inv)

theorem observations {s x} (h : Observes s x) :
    s.mem = x.mem ∧ s.cpus.length = x.cpus.length ∧
    ∀ i (hs : i < s.cpus.length) (hx : i < x.cpus.length),
      RelatedRegs s.cpus[i].regs x.cpus[i].regs ∧ s.cpus[i].buf = x.cpus[i].buf := by
  obtain ⟨a,rel,obs⟩ := h
  obtain ⟨mem,len,cpu⟩ := GuardTrace.observations obs
  refine ⟨rel.memory.trans mem,rel.length.trans len,?_⟩
  intro i hs hx
  have ha : i < a.cpus.length := rel.length ▸ hs
  rw [← (cpu i ha hx).1,← (cpu i ha hx).2]
  exact ⟨(rel.cpu i hs ha).regs,(rel.cpu i hs ha).buffer.symm⟩

/-- A concrete byte inventory must match every CPU's guarded body. -/
def Images (s : Control.Machine) (bytes : Nat → List UInt8) : Prop :=
  ∀ j (hj : j < s.cpus.length), emit s.cpus[j].image = some (bytes j)

theorem Images.admitted {s bytes} (h : Images s bytes) : Admitted s := by
  intro u hu
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hu
  have eq := h j hj
  unfold emit at eq
  split at eq <;> first | assumption | contradiction

/-- One certificate covers original source behavior and each sampled native
load. Empty buffers are required only for load safety, not trace simulation. -/
theorem checked_trace_words {s xs bytes} (images : Images s bytes) (inv : WordInv s)
    (tr : Prefix.Trace Step (compileMachine (transform (allocate s))) xs) :
    (∃ ss, Prefix.Trace Sample s ss ∧ Prefix.Aligned Observes ss xs) ∧
    ((∀ u ∈ s.cpus, u.buf = []) → ∀ x ∈ xs, ∀ j (hx : j < x.cpus.length)
      (_hs : j < s.cpus.length) rd ra, fetch x.cpus[j] = some (.ld rd ra) →
        x.cpus[j].buf = [] ∧ dec (((bytes j).map UInt8.toNat).drop
          (bpos x.cpus[j].image x.cpus[j].pc.toNat)) = some (.ld rd ra,blen (.ld rd ra))) := by
  refine ⟨compile_trace_words tr images.admitted inv,?_⟩
  intro empty x seen j hx hs rd ra ld
  have clear : ∀ u ∈ (allocate s).cpus, u.buf = [] := by
    intro v hv
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hv
    exact empty u hu
  have ha : j < (allocate s).cpus.length := by simpa [allocate] using hs
  have ok : GuardTrace.admit (allocate s).cpus[j].image (bytes j) := by
    have eq := images j hs
    rw [emit,ite_eq_left (images.admitted _ (List.getElem_mem hs))] at eq
    apply decide_eq_true
    simpa only [allocate,List.getElem_map,allocateCpu] using eq
  exact GuardTrace.load_bytes_words tr (allocated_inv inv) clear seen j hx ha ok ld

theorem checked_trace {s xs bytes} (images : Images s bytes) (inv : Control.Inv s)
    (tr : Prefix.Trace Step (compileMachine (transform (allocate s))) xs) :
    (∃ ss, Prefix.Trace Sample s ss ∧ Prefix.Aligned Observes ss xs) ∧
    ((∀ u ∈ s.cpus, u.buf = []) → ∀ x ∈ xs, ∀ j (hx : j < x.cpus.length)
      (_hs : j < s.cpus.length) rd ra, fetch x.cpus[j] = some (.ld rd ra) →
        x.cpus[j].buf = [] ∧ dec (((bytes j).map UInt8.toNat).drop
          (bpos x.cpus[j].image x.cpus[j].pc.toNat)) = some (.ld rd ra,blen (.ld rd ra))) :=
  checked_trace_words images (of_boolean inv) tr

end FormLang.Backend.X64.TsoCfg.Homes
