import FormLang.Backend.X64TsoCfgGpAlloc

/-! Byte PCs for the allocated and fenced GP-relative path. A byte CPU has no
instruction list or source PC. Fetch uses `X64.dec` on its immutable body,
branches use signed displacements from the end of the decoded instruction,
and data retirement uses the existing x64-TSO rule. No linked loader, faults,
self-modifying code, arbitrary byte entry or fairness assumption. -/
namespace FormLang.Backend.X64.TsoCfg.Gp
open Isa Sys.Tso Control.Fence
open TsoRefine (File Queue view)

namespace Fenced

structure ByteCpu where
  pc : Int
  regs : File
  buf : Queue
  zf : Bool

structure ByteMachine where
  cpus : List ByteCpu
  mem : File

def read (bytes : List UInt8) (pc : Int) : Option (XInstr × Nat) :=
  if 0 ≤ pc then dec ((bytes.map UInt8.toNat).drop pc.toNat) else none

/-- A byte fetch determines *both* the effect and the fall-through length.
The displacement is added to the byte position *after* JZ or JMP. -/
inductive Issue (bytes : List UInt8) (u : ByteCpu) (m : File) : ByteCpu → Prop where
  | data {i n r b} : read bytes u.pc = some (i,n) →
      TsoRefine.Retire ⟨[i],u.regs,u.buf⟩ m ⟨[],r,b⟩ →
      Issue bytes u m {u with pc := u.pc+n,regs := r,buf := b}
  | test {r n} : read bytes u.pc = some (.test r,n) →
      Issue bytes u m {u with pc := u.pc+n, zf := (X64.exec1 (.test r) (flags u.regs u.zf)).zf}
  | branch {o n} : read bytes u.pc = some (.jz o,n) →
      Issue bytes u m {u with pc := if u.zf then u.pc+n+o else u.pc+n}
  | jump {o n} : read bytes u.pc = some (.jmp o,n) →
      Issue bytes u m {u with pc := u.pc+n+o}

inductive ByteLocal (bytes : List UInt8) (u : ByteCpu) (m : File) : ByteCpu → File → Prop where
  | issue {v} : Issue bytes u m v → ByteLocal bytes u m v m
  | flush {a w b} : u.buf = (a,w)::b → ByteLocal bytes u m {u with buf := b} (upd m a w)

/-- One CPU retirement, one FIFO publication, or arbitrary 64-bit interference
that does not change CPUs. No control-flow certificate is a step premise. -/
def ByteStep (bytes : Nat → List UInt8) (x y : ByteMachine) : Prop :=
  (∃ i, ∃ h : i < x.cpus.length, ∃ v n,
    ByteLocal (bytes i) x.cpus[i] x.mem v n ∧ y = ⟨x.cpus.set i v,n⟩) ∨
  (y.cpus = x.cpus ∧ ∀ a, y.mem a < W64)

def bytePC (code : List XInstr) (pc : Int) : Int :=
  if 0 ≤ pc then bpos code pc.toNat else -1

def projectCpu (u : Cpu) : ByteCpu := ⟨bytePC u.image u.pc,u.regs,u.buf,u.zf⟩

def project (x : Machine) : ByteMachine := ⟨x.cpus.map projectCpu,x.mem⟩

/-- In particular, a PC at or past the end cannot decode an extra instruction. -/
theorem Encoding.lookup {bytes u} (ok : Encoding u.image bytes) :
    read bytes (projectCpu u).pc =
      (fetch u).map fun i => (withRel (relAt u.image u.pc.toNat i) i,blen i) := by
  simp only [projectCpu,bytePC,fetch,fetchX,read]
  by_cases pos : 0 ≤ u.pc
  · simp only [pos,ite_true,Int.natCast_nonneg,Int.toNat_natCast]
    by_cases h : u.pc.toNat < u.image.length
    · rw [List.getElem?_eq_getElem h]; exact (ok.2 _ h).1
    · have past : u.image.length ≤ u.pc.toNat := by omega
      have endPC : bpos u.image u.pc.toNat = bytes.length := by
        rw [ok.1]; simp [bpos,List.take_of_length_le past]
      rw [List.getElem?_eq_none past,endPC,List.drop_eq_nil_of_le (by simp)]
      rfl
  · simp [pos]

theorem Encoding.recover {bytes u i n} (ok : Encoding u.image bytes)
    (hit : read bytes (projectCpu u).pc = some (i,n)) :
    ∃ j, fetch u = some j ∧ withRel (relAt u.image u.pc.toNat j) j = i ∧ blen j = n := by
  rw [ok.lookup] at hit
  obtain ⟨j,hj,eq⟩ := Option.map_eq_some_iff.mp hit
  exact ⟨j,hj,Prod.mk.inj eq⟩

theorem fallthrough {u i} (hit : fetch u = some i) :
    (projectCpu u).pc + blen i = bytePC u.image (u.pc+1) := by
  unfold fetch fetchX at hit
  split at hit
  · rename_i pos
    have size : bpos u.image (u.pc.toNat+1) = bpos u.image u.pc.toNat + blen i := by
      simp [bpos,List.take_add_one,hit]
    simp only [projectCpu,bytePC,pos,show 0 ≤ u.pc+1 by omega,ite_true,
      show (u.pc+1).toNat = u.pc.toNat+1 by omega,size,Int.natCast_add]
  · contradiction

theorem Encoding.taken {bytes u i o} (ok : Encoding u.image bytes) (hit : fetch u = some i)
    (edge : i = .jz o ∨ i = .jmp o) :
    (projectCpu u).pc + blen i + relAt u.image u.pc.toNat i = bytePC u.image (u.pc+o) := by
  rw [fallthrough hit]
  unfold fetch fetchX at hit
  split at hit
  · rename_i pos
    obtain ⟨h,eq⟩ := List.getElem?_eq_some_iff.mp hit
    have br := (ok.2 _ h).2
    rw [eq] at br
    obtain ⟨lo,_,target⟩ := relAt_target edge br
    rw [Int.toNat_of_nonneg pos] at lo target
    simp only [bytePC,lo,show 0 ≤ u.pc+1 by omega,ite_true,
      show (u.pc+1).toNat = u.pc.toNat+1 by omega,target]
  · contradiction

private theorem data_plain {i r b m s q} (act : TsoRefine.Retire ⟨[i],r,b⟩ m ⟨[],s,q⟩)
    {j d} (eq : withRel d j = i) : j = i := by
  subst i; cases j <;> first | rfl | cases act

private theorem as_test {j d r} (eq : withRel d j = .test r) : j = .test r := by
  cases j <;> cases eq; rfl

private theorem as_branch {j d o} (eq : withRel d j = .jz o) : ∃ k, j = .jz k ∧ d = o := by
  cases j <;> cases eq; exact ⟨_,rfl,rfl⟩

private theorem as_jump {j d o} (eq : withRel d j = .jmp o) : ∃ k, j = .jmp k ∧ d = o := by
  cases j <;> cases eq; exact ⟨_,rfl,rfl⟩

/-- Lift a retirement driven by the bytes alone, including a taken back edge
or an untaken branch. No assumption that the successor is an instruction PC. -/
theorem Encoding.issue {bytes u m v} (ok : Encoding u.image bytes)
    (act : Issue bytes (projectCpu u) m v) : ∃ y, Retire u m y ∧ projectCpu y = v := by
  cases act with
  | data hit data =>
    obtain ⟨j,f,eq,rfl⟩ := ok.recover hit
    have same := data_plain data eq
    subst j
    refine ⟨_,.data f data,?_⟩
    rw [fallthrough f]; rfl
  | test hit =>
    obtain ⟨j,f,eq,rfl⟩ := ok.recover hit
    obtain rfl := as_test eq
    refine ⟨_,.test f,?_⟩
    rw [fallthrough f]; rfl
  | branch hit =>
    obtain ⟨j,f,eq,rfl⟩ := ok.recover hit
    obtain ⟨k,rfl,rfl⟩ := as_branch eq
    refine ⟨_,.branch f rfl,?_⟩
    rw [ok.taken f (.inl rfl),fallthrough f]
    cases z : u.zf <;> simp [flags,TsoControl.flags,projectCpu,z]
  | jump hit =>
    obtain ⟨j,f,eq,rfl⟩ := ok.recover hit
    obtain ⟨k,rfl,rfl⟩ := as_jump eq
    refine ⟨_,.jump f rfl,?_⟩
    rw [ok.taken f (.inr rfl)]; rfl

private theorem data_fixed {i r b m s q} (act : TsoRefine.Retire ⟨[i],r,b⟩ m ⟨[],s,q⟩) (d) :
    withRel d i = i := by cases act <;> rfl

theorem Encoding.retire {bytes u m v} (ok : Encoding u.image bytes) (act : Retire u m v) :
    Issue bytes (projectCpu u) m (projectCpu v) := by
  cases act with
  | @data i r b hit data =>
    have h : read bytes (projectCpu u).pc = some (i,blen i) := by
      rw [ok.lookup,hit,Option.map_some,data_fixed data]
    have a := Issue.data h data
    rw [fallthrough hit] at a
    exact a
  | test hit =>
    have a := Issue.test (m := m) (u := projectCpu u) (bytes := bytes)
      (by rw [ok.lookup,hit]; rfl)
    rw [fallthrough hit] at a
    exact a
  | branch hit target =>
    cases target
    have a := Issue.branch (m := m) (u := projectCpu u) (bytes := bytes)
      (by rw [ok.lookup,hit]; rfl)
    rw [ok.taken hit (.inl rfl),fallthrough hit] at a
    cases z : u.zf <;> simpa [projectCpu,flags,TsoControl.flags,z] using a
  | jump hit target =>
    cases target
    have a := Issue.jump (m := m) (u := projectCpu u) (bytes := bytes)
      (by rw [ok.lookup,hit]; rfl)
    rw [ok.taken hit (.inr rfl)] at a
    exact a

theorem Encoding.local_iff {bytes u m v n} (ok : Encoding u.image bytes) :
    ByteLocal bytes (projectCpu u) m v n ↔ ∃ y, Local u m y n ∧ projectCpu y = v := by
  constructor
  · intro act
    cases act with
    | issue act =>
      obtain ⟨y,step,eq⟩ := ok.issue act
      exact ⟨_,.issue step,eq⟩
    | flush head =>
      rcases u with ⟨p,k,r,b,z⟩
      dsimp only [projectCpu] at head
      subst b; exact ⟨_,.flush,rfl⟩
  · rintro ⟨y,act,rfl⟩
    cases act with
    | issue a => exact .issue (ok.retire a)
    | flush => exact .flush rfl

def Layout (bytes : Nat → List UInt8) (x : Machine) : Prop :=
  ∀ j (hj : j < x.cpus.length), Encoding x.cpus[j].image (bytes j)

theorem Layout.seen {bytes x xs y} (ok : Layout bytes x) (tr : Prefix.Trace EnvStep x xs)
    (member : y ∈ xs) : Layout bytes y := by
  have eq := image_at tr member
  intro j hj
  have len : y.cpus.length = x.cpus.length := by simpa using congrArg List.length eq
  have h : j < x.cpus.length := len ▸ hj
  have same := congrArg (fun imgs => imgs[j]?) eq
  simp [List.getElem?_eq_getElem h,List.getElem?_eq_getElem hj] at same
  rw [same]; exact ok j h

theorem Layout.preserve {bytes x y} (ok : Layout bytes x) (step : EnvStep x y) : Layout bytes y :=
  ok.seen (.next step (.stop _)) (by simp)

theorem Layout.step_iff {bytes x y} (ok : Layout bytes x) :
    ByteStep bytes (project x) y ↔ ∃ z, EnvStep x z ∧ project z = y := by
  constructor
  · rintro (⟨i,hi,v,n,act,rfl⟩ | ⟨cpus,words⟩)
    · have h : i < x.cpus.length := by simpa [project] using hi
      simp only [project,List.getElem_map] at act
      obtain ⟨u,step,rfl⟩ := (ok i h).local_iff.mp act
      exact ⟨_,.inl ⟨i,h,_,_,step,rfl⟩,by simp [project,List.map_set]⟩
    · exact ⟨⟨x.cpus,y.mem⟩,.inr ⟨rfl,words⟩,congrArg (fun us => ByteMachine.mk us y.mem) cpus.symm⟩
  · rintro ⟨z,⟨i,hi,u,n,act,rfl⟩ | ⟨cpus,words⟩,rfl⟩
    · refine .inl ⟨i,by simpa [project] using hi,projectCpu u,n,?_,by simp [project,List.map_set]⟩
      simp only [project,List.getElem_map]
      exact (ok i hi).local_iff.mpr ⟨u,act,rfl⟩
    · exact .inr ⟨by simp [project,cpus],words⟩

/-- Exact correspondence of finite traces. Every decoded retirement and every
flush has one sample. Foreign writes need not avoid any data addresses. -/
theorem Layout.trace_iff {bytes x ys} (ok : Layout bytes x) :
    Prefix.Trace (ByteStep bytes) (project x) ys ↔
      ∃ xs, Prefix.Trace EnvStep x xs ∧ xs.map project = ys := by
  constructor
  · intro run
    generalize eq : project x = y at run
    induction run generalizing x with
    | stop => exact ⟨_,.stop _,by simp [eq]⟩
    | next event _ ih =>
      subst eq
      obtain ⟨z,step,h⟩ := ok.step_iff.mp event
      obtain ⟨zs,path,rfl⟩ := ih (ok.preserve step) h
      exact ⟨_,.next step path,rfl⟩
  · rintro ⟨xs,path,rfl⟩
    induction path with
    | stop => exact .stop _
    | next event _ ih => exact .next (ok.step_iff.mpr ⟨_,event,rfl⟩) (ih (ok.preserve event))

end Fenced

namespace Alloc

/-- Check homes before applying the existing GP-relative guarded emitter.
Failure is rejection, not a fallback to a direct-address body. -/
def emit (p : List Control.Instr) : Option (List UInt8) :=
  if p.all Homes.checked then Fenced.emit (p.map Homes.assign) else none

def Images (s : Control.Machine) (bytes : Nat → List UInt8) : Prop :=
  ∀ j (hj : j < s.cpus.length), emit s.cpus[j].image = some (bytes j)

theorem Images.admitted {s bytes} (images : Images s bytes) : Homes.Admitted s := by
  intro u hu
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hu
  have ok := images j hj
  unfold emit at ok
  split at ok <;> first | assumption | contradiction

theorem Images.layout {s bytes} (images : Images s bytes) (g m) :
    Fenced.Layout bytes (compileMachine g (transform (Homes.allocate s)) m) := by
  intro j hj
  have h : j < s.cpus.length := by simpa [compileMachine,transform,Homes.allocate] using hj
  have ok := images j h
  rw [emit,ite_eq_left (images.admitted _ (List.getElem_mem h))] at ok
  simp only [compileMachine,transform,Homes.allocate,List.getElem_map,compileCpu,instrument,
    Homes.allocateCpu]
  exact Fenced.encoding (decide_eq_true ok)

/-- From signed-displacement byte fetches to one execution of the original
source, before allocation, guard insertion or LEA expansion. -/
theorem emitted_trace {g s m bytes ys} (images : Images s bytes) (mem : s.mem = view g m)
    (safe : Safe g s) (run : Prefix.Trace (Fenced.ByteStep bytes)
      (Fenced.project (compileMachine g (transform (Homes.allocate s)) m)) ys) :
    ∃ xs ss, Prefix.Trace EnvStep (compileMachine g (transform (Homes.allocate s)) m) xs ∧
      xs.map Fenced.project = ys ∧ Prefix.Trace SourceStep s ss ∧ Prefix.Aligned (Observes g) ss xs := by
  obtain ⟨xs,path,eq⟩ := (images.layout g m).trace_iff.mp run
  obtain ⟨ss,src,pairs⟩ := compile_trace_src images.admitted mem safe path
  exact ⟨xs,ss,path,eq,src,pairs⟩

end Alloc
end FormLang.Backend.X64.TsoCfg.Gp
