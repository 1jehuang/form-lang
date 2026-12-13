import FormLang.Backend.X64TsoControl

/-! Generic immutable static CFG lowering at the direct byte-cell/register
interface. This does not perform `homeO` allocation or `GP + 8*a` decoding.
TEST and JZ are distinct retirements, including across arbitrary FIFO flushes. -/
namespace FormLang.Backend.X64.TsoCfg
open Isa Sys.Tso

/-- One native data instruction. Unsupported source effects emit RET, which
cannot retire in this model and are excluded by `Supported`. -/
def effectCode : TOp → XInstr
  | .basic (.li d n) => .movI d n
  | .basic (.add d a b) => .lea d a b
  | .basic (.ld d a) => .ld d a
  | .basic (.st a s) => .st a s
  | .basic .fence | .mfence => .mfence
  | _ => .ret

def Supported : TOp → Prop
  | .basic (.li ..) | .basic (.add ..) | .basic (.ld ..)
  | .basic (.st ..) | .basic .fence | .mfence => True
  | _ => False

def width : Control.Instr → Nat
  | .branchZero .. => 2
  | _ => 1

/-- Native instruction index of a source PC. An out-of-image target maps to
native termination, just as an out-of-image source PC cannot issue. -/
def offset : List Control.Instr → Nat → Nat
  | _, 0 => 0
  | [], _+1 => 0
  | i::p, k+1 => width i + offset p k

def block (p : List Control.Instr) (pc : Nat) : Control.Instr → List XInstr
  | .effect o => [effectCode o]
  | .branchZero r target =>
      [.test r, .jz ((offset p target : Int) - (offset p pc + 1))]
  | .jump target => [.jmp ((offset p target : Int) - offset p pc)]

def firstCode (p : List Control.Instr) (pc : Nat) : Control.Instr → XInstr
  | .effect o => effectCode o
  | .branchZero r _ => .test r
  | .jump target => .jmp ((offset p target : Int) - offset p pc)

def lowerFrom (p : List Control.Instr) : Nat → List Control.Instr → List XInstr
  | _, [] => []
  | k, i::is => block p k i ++ lowerFrom p (k+1) is

def lower (p : List Control.Instr) := lowerFrom p 0 p

@[simp] theorem block_length (p k i) : (block p k i).length = width i := by
  cases i <;> rfl

private theorem lookup_from (p q : List Control.Instr) (k pc : Nat) :
    (lowerFrom p k q)[offset q pc]? =
      (q[pc]?).map (fun i => firstCode p (k+pc) i) := by
  induction q generalizing k pc with
  | nil => cases pc <;> simp [lowerFrom,offset]
  | cons i q ih =>
    cases pc with
    | zero => cases i <;> simp [lowerFrom,offset,block,firstCode]
    | succ pc =>
      simp only [lowerFrom,offset,List.getElem?_cons_succ]
      rw [← block_length p k i, List.getElem?_append_right (by omega)]
      simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih (k+1) pc

private theorem offset_next {p : List Control.Instr} {pc i}
    (h : p[pc]? = some i) : offset p (pc+1) = offset p pc + width i := by
  induction p generalizing pc with
  | nil => simp at h
  | cons a p ih =>
    cases pc with
    | zero => simp at h; subst i; simp [offset]
    | succ pc =>
      simp only [List.getElem?_cons_succ] at h
      simpa [offset,Nat.add_assoc] using congrArg (width a + ·) (ih h)

structure Cpu where
  image : List XInstr
  pc : Int
  regs : Nat → Nat
  buf : List (Nat × Nat) := []
  zf : Bool := false

structure Machine where
  cpus : List Cpu
  mem : Nat → Nat

def fetch (u : Cpu) := fetchX u.image u.pc
abbrev flags := TsoControl.flags

/-- Native data retirement is exactly the existing x64-TSO singleton rule,
not a source effect or a supplied simulation premise. -/
inductive Retire : Cpu → (Nat → Nat) → Cpu → Prop where
  | data {u m i r b} : fetch u = some i →
      TsoRefine.Retire ⟨[i],u.regs,u.buf⟩ m ⟨[],r,b⟩ →
      Retire u m {u with pc := u.pc+1, regs := r, buf := b}
  | test {u m r} : fetch u = some (.test r) →
      Retire u m {u with pc := u.pc+1, zf := (X64.exec1 (.test r) (flags u.regs u.zf)).zf}
  | branch {u m o pc} : fetch u = some (.jz o) →
      next (.jz o) u.pc (flags u.regs u.zf) = some pc →
      Retire u m {u with pc := pc}
  | jump {u m o pc} : fetch u = some (.jmp o) →
      next (.jmp o) u.pc (flags u.regs u.zf) = some pc →
      Retire u m {u with pc := pc}

inductive Local : Cpu → (Nat → Nat) → Cpu → (Nat → Nat) → Prop where
  | issue {u m v} : Retire u m v → Local u m v m
  | flush {p pc r a v b z m} :
      Local ⟨p,pc,r,(a,v)::b,z⟩ m ⟨p,pc,r,b,z⟩ (upd m a v)

theorem Retire.image {u m v} (act : Retire u m v) : v.image = u.image := by
  cases act <;> rfl

theorem Local.image {u m v n} (act : Local u m v n) : v.image = u.image := by
  cases act with
  | issue act => exact act.image
  | flush => rfl

/-- Boundary plus one pending-JZ phase. Both phases retain immutable code and
all source data. Pending JZ records the actual TEST result, not current memory. -/
inductive Match : Control.Cpu → Cpu → Prop where
  | start {p pc r b z} :
      Match ⟨p,pc,r,b⟩ ⟨lower p,offset p pc,r,b,z⟩
  | tested {p pc r b a target} : p[pc]? = some (.branchZero a target) →
      Match ⟨p,pc,r,b⟩ ⟨lower p,(offset p pc : Int)+1,r,b,decide (r a = 0)⟩

/-- Numeric fit and instruction support only. There is no scheduling,
termination, future branch, or simulation condition here. -/
def EffectFits (o : TOp) (r : Nat → Nat) (b : List (Nat × Nat)) (m : Nat → Nat) : Prop :=
  match o with
  | .basic (.li _ n) => n < W64
  | .basic (.add _ a c) => r a + r c < W64
  | .basic (.ld _ a) => readB b m (r a) < W64
  | .basic (.st _ s) => r s < W64
  | _ => True

def Fits (t : Control.Cpu) (m : Nat → Nat) : Prop :=
  ∀ o, t.image[t.pc]? = some (.effect o) →
    Supported o ∧ EffectFits o t.regs t.buf m

private theorem fetch_start (p pc r b z) :
    fetch ⟨lower p,offset p pc,r,b,z⟩ =
      (p[pc]?).map (fun i => firstCode p pc i) := by
  simp only [fetch,fetchX,Int.natCast_nonneg,ite_true,Int.toNat_natCast,lower]
  simpa using lookup_from p p 0 pc

private theorem fetch_tested {p pc a target r b z}
    (h : p[pc]? = some (.branchZero a target)) :
    fetch ⟨lower p,(offset p pc : Int)+1,r,b,z⟩ =
      some (.jz ((offset p target : Int) - (offset p pc + 1))) := by
  have inside : ∀ (q : List Control.Instr) (k j : Nat),
      q[j]? = some (.branchZero a target) →
      (lowerFrom p k q)[offset q j + 1]? =
        some (.jz ((offset p target : Int) - (offset p (k+j) + 1))) := by
    intro q
    induction q with
    | nil => intro k j hj; simp at hj
    | cons i q ih =>
      intro k j hj
      cases j with
      | zero =>
        simp at hj; subst i
        simp [lowerFrom,offset,block]
      | succ j =>
        simp only [List.getElem?_cons_succ] at hj
        simp only [lowerFrom,offset]
        rw [List.getElem?_append_right (by simp; omega)]
        have sub : width i + (offset q j + 1) - width i = offset q j + 1 := by omega
        simpa only [block_length,Nat.add_assoc,sub,Nat.add_comm 1 j] using ih (k+1) j hj
  have nonneg : (0 : Int) ≤ (offset p pc : Int)+1 := by omega
  simpa [fetch,fetchX,nonneg,lower] using inside p 0 pc h

private theorem effect_sim {o r b m r' b'}
    (support : Supported o)
    (fit : EffectFits o r b m)
    (act : TsoRefine.Retire ⟨[effectCode o],r,b⟩ m ⟨[],r',b'⟩) :
    Sys.Tso.exec1 o r b m = some (r',b',m) := by
  cases o with
  | basic op =>
    cases op <;> simp only [Supported] at support
    all_goals try contradiction
    all_goals cases act <;> simp_all [EffectFits,Sys.Tso.exec1,Nat.mod_eq_of_lt]
  | mfence => cases act; rfl
  | xchg => contradiction
  | cmpxchg => contradiction
  | xadd => contradiction

private theorem effect_not_test (o r) : effectCode o ≠ .test r := by
  cases o <;> simp [effectCode]
  rename_i op; cases op <;> simp

private theorem effect_not_branch (o d) : effectCode o ≠ .jz d := by
  cases o <;> simp [effectCode]
  rename_i op; cases op <;> simp

private theorem effect_not_jump (o d) : effectCode o ≠ .jmp d := by
  cases o <;> simp [effectCode]
  rename_i op; cases op <;> simp

private theorem issue_sim {t u m v} (rel : Match t u) (ok : Fits t m)
    (act : Retire u m v) :
    ∃ s, (s = t ∨ Control.Local t m s m) ∧ Match s v := by
  cases rel with
  | @start p pc r b z =>
    cases hp : p[pc]? with
    | none => cases act <;> simp [fetch_start,hp] at *
    | some i =>
      have advance := offset_next hp
      cases i with
      | effect o =>
        obtain ⟨support,fit⟩ := ok o hp
        cases act with
        | data hf hd =>
          simp only [fetch_start,hp,Option.map_some,firstCode,Option.some.injEq] at hf
          subst_vars
          have source := effect_sim (r := r) (b := b) (m := m) support fit hd
          refine ⟨_,.inr (.effect hp source),?_⟩
          simpa [advance,width,Int.natCast_add] using (Match.start (p := p) (pc := pc+1))
        | test hf =>
          simp only [fetch_start,hp,Option.map_some,firstCode,Option.some.injEq] at hf
          exact False.elim (effect_not_test _ _ hf)
        | branch hf _ =>
          simp only [fetch_start,hp,Option.map_some,firstCode,Option.some.injEq] at hf
          exact False.elim (effect_not_branch _ _ hf)
        | jump hf _ =>
          simp only [fetch_start,hp,Option.map_some,firstCode,Option.some.injEq] at hf
          exact False.elim (effect_not_jump _ _ hf)
      | branchZero a target =>
        cases act with
        | data hf hd =>
          simp only [fetch_start,hp,Option.map_some,firstCode,Option.some.injEq] at hf
          subst_vars; cases hd
        | test hf =>
          simp only [fetch_start,hp,Option.map_some,firstCode,Option.some.injEq,XInstr.test.injEq] at hf
          subst_vars
          refine ⟨⟨p,pc,r,b⟩,.inl rfl,?_⟩
          exact Match.tested hp
        | branch hf _ => simp [fetch_start,hp,firstCode] at hf
        | jump hf _ => simp [fetch_start,hp,firstCode] at hf
      | jump target =>
        cases act with
        | data hf hd =>
          simp only [fetch_start,hp,Option.map_some,firstCode,Option.some.injEq] at hf
          subst_vars; cases hd
        | test hf => simp [fetch_start,hp,firstCode] at hf
        | branch hf _ => simp [fetch_start,hp,firstCode] at hf
        | jump hf hn =>
          simp only [fetch_start,hp,Option.map_some,firstCode,Option.some.injEq,XInstr.jmp.injEq] at hf
          subst_vars
          simp only [next,Option.some.injEq] at hn
          have eq : (offset p pc : Int) + ((offset p target : Int) - offset p pc) = offset p target := by omega
          rw [eq] at hn
          subst_vars
          exact ⟨_,.inr (.jump hp),.start⟩
  | @tested p pc r b a target hp =>
    have advance := offset_next hp
    cases act with
    | data hf hd => rw [fetch_tested hp] at hf; cases hf; cases hd
    | test hf => simp [fetch_tested hp] at hf
    | jump hf _ => simp [fetch_tested hp] at hf
    | branch hf hn =>
      rw [fetch_tested hp] at hf
      cases hf
      by_cases e : r a = 0
      · simp [next,flags,TsoControl.flags,e] at hn
        have eq : (offset p pc : Int)+1 + ((offset p target : Int) - (offset p pc+1)) = offset p target := by omega
        rw [eq] at hn
        subst_vars
        refine ⟨_,.inr (.branch hp),?_⟩
        simpa [e] using (Match.start (p := p) (pc := target) (r := r) (b := b) (z := true))
      · simp [next,flags,TsoControl.flags,e] at hn
        subst_vars
        have eq : (offset p (pc+1) : Int) = (offset p pc : Int)+1+1 := by
          simp [advance,width,Int.natCast_add]; omega
        refine ⟨_,.inr (.branch hp),?_⟩
        simpa [e,eq] using (Match.start (p := p) (pc := pc+1) (r := r) (b := b) (z := false))

theorem local_sim {t u m v n} (rel : Match t u) (ok : Fits t m)
    (act : Local u m v n) :
    ∃ s, ((s = t ∧ n = m) ∨ Control.Local t m s n) ∧ Match s v := by
  cases act with
  | issue act =>
    obtain ⟨s,event,rel⟩ := issue_sim rel ok act
    exact ⟨s,event.imp_left (fun e => ⟨e,rfl⟩),rel⟩
  | flush =>
    cases rel with
    | start => exact ⟨_,.inr .flush,.start⟩
    | tested hp => exact ⟨_,.inr .flush,.tested hp⟩

structure Related (c : Control.Machine) (x : Machine) : Prop where
  mem : c.mem = x.mem
  len : c.cpus.length = x.cpus.length
  cpu : ∀ i (hc : i < c.cpus.length) (hx : i < x.cpus.length), Match c.cpus[i] x.cpus[i]

def Step (x y : Machine) : Prop := ∃ i, ∃ h : i < x.cpus.length, ∃ u n,
  Local x.cpus[i] x.mem u n ∧ y = ⟨x.cpus.set i u,n⟩

def SampleStep (c d : Control.Machine) : Prop := c = d ∨ Control.Step c d

def Safe (c : Control.Machine) : Prop :=
  ∀ d, Control.Run c d → ∀ t ∈ d.cpus, Fits t d.mem

/-- All CPU choices and FIFO publications, including a flush between TEST and
JZ, preserve one source step or the explicit TEST stutter. -/
theorem step_sim {c x y} (rel : Related c x) (act : Step x y)
    (ok : ∀ t ∈ c.cpus, Fits t c.mem) :
    ∃ d, SampleStep c d ∧ Related d y := by
  obtain ⟨i,hi,u,n,act,rfl⟩ := act
  have hc : i < c.cpus.length := rel.len.symm ▸ hi
  have fit := ok _ (List.getElem_mem hc)
  rw [rel.mem] at fit
  obtain ⟨s,event,h⟩ := local_sim (rel.cpu i hc hi) fit act
  have next : Related ⟨c.cpus.set i s,n⟩ ⟨x.cpus.set i u,n⟩ := by
    refine ⟨rfl,by simp [rel.len],?_⟩
    intro j hj hk
    simp only [List.length_set] at hj hk
    by_cases e : i = j
    · subst j; simpa [hj,hk] using h
    · simp [List.getElem_set_ne e,rel.cpu j hj hk]
  rcases event with ⟨rfl,rfl⟩ | event
  · have eq : c = ⟨c.cpus.set i c.cpus[i],x.mem⟩ := by simp [← rel.mem]
    exact ⟨c,.inl rfl,eq.symm ▸ next⟩
  · rw [← rel.mem] at event
    exact ⟨_,.inr ⟨i,hc,s,n,event,rfl⟩,next⟩

/-- A coherent source trace for every finite native trace, with a sample per
individual retirement or flush. Prefixes may stop between TEST and JZ. There
is no loop-unrolling bound, whole-loop transition or fairness hypothesis. -/
theorem trace_sim {x xs} (tr : Prefix.Trace Step x xs) {c}
    (rel : Related c x) (safe : Safe c) :
    ∃ cs, Prefix.Trace SampleStep c cs ∧ Prefix.Aligned Related cs xs := by
  induction tr generalizing c with
  | stop => exact ⟨_,.stop _,.cons rel .nil⟩
  | next act _ ih =>
    obtain ⟨d,event,rd⟩ := step_sim rel act (safe _ (.refl _))
    have sd : Safe d := by
      intro e run
      rcases event with rfl | st
      · exact safe e run
      · exact safe e (.step st run)
    obtain ⟨cs,ts,aligned⟩ := ih rd sd
    exact ⟨c::cs,.next event ts,.cons rel aligned⟩

/-- Store forwarding preserves any strict numeric bound, for every address. -/
theorem readB_bound {b m a bound}
    (hb : ∀ w ∈ b, w.2 < bound) (hm : ∀ a, m a < bound) :
    readB b m a < bound := by
  have fold : ∀ (xs : List (Nat × Nat)) (acc : Option Nat),
      (∀ w ∈ xs, w.2 < bound) → (∀ v, acc = some v → v < bound) →
      ∀ v, xs.foldl (fun acc w => if w.1 = a then some w.2 else acc) acc = some v → v < bound := by
    intro xs
    induction xs with
    | nil => intro acc _ h; exact h
    | cons w ws ih =>
      intro acc h ha
      apply ih
      · intro v hv; exact h v (by simp [hv])
      · intro v hv
        dsimp only at hv
        split at hv
        · cases hv; exact h w (by simp)
        · exact ha v hv
  have h := fold b none hb (by simp)
  unfold readB
  cases e : b.foldl (fun acc w => if w.1 = a then some w.2 else acc) none with
  | none => simpa [e] using hm a
  | some v => simpa [e] using h v e

/-- A checkable Boolean initial invariant discharges support and all future
numeric fit obligations for arbitrary static CFGs and runtime back edges. -/
theorem boolean_safe {c} (inv : Control.Inv c) : Safe c := by
  intro d run t ht o atPC
  have invariant := Control.run_invariant run inv
  obtain ⟨code,hr,hb⟩ := invariant.2 t ht
  have op := code o (List.mem_of_getElem? atPC)
  have mem : ∀ a, d.mem a < W64 := by
    intro a; have := invariant.1 a; dsimp only [W64]; omega
  have queue : ∀ w ∈ t.buf, w.2 < W64 := by
    intro w hw; have := hb w hw; dsimp only [W64]; omega
  have regs : ∀ a, t.regs a < W64 := by
    intro a; have := hr a; dsimp only [W64]; omega
  cases o with
  | basic op' =>
    cases op' <;> simp only [Control.booleanOp] at op
    all_goals try contradiction
    all_goals simp only [Supported,EffectFits,true_and]
    · dsimp only [W64]; omega
    · exact readB_bound queue mem
    · exact regs _
  | mfence => exact ⟨True.intro,True.intro⟩
  | xchg => contradiction
  | cmpxchg => contradiction
  | xadd => contradiction

def compileCpu (t : Control.Cpu) : Cpu :=
  ⟨lower t.image,offset t.image t.pc,t.regs,t.buf,false⟩

def compileMachine (c : Control.Machine) : Machine :=
  ⟨c.cpus.map compileCpu,c.mem⟩

theorem compile_related (c : Control.Machine) : Related c (compileMachine c) := by
  refine ⟨rfl,by simp [compileMachine],?_⟩
  intro i hi hx
  simpa [compileMachine,compileCpu] using
    (Match.start (p := c.cpus[i].image) (pc := c.cpus[i].pc)
      (r := c.cpus[i].regs) (b := c.cpus[i].buf) (z := false))

/-- The ready-to-use compiler theorem: Boolean source initialization, arbitrary
native runtime trace, one corresponding source trace. -/
theorem compile_trace {c xs}
    (tr : Prefix.Trace Step (compileMachine c) xs) (inv : Control.Inv c) :
    ∃ cs, Prefix.Trace SampleStep c cs ∧ Prefix.Aligned Related cs xs :=
  trace_sim tr (compile_related c) (boolean_safe inv)

end FormLang.Backend.X64.TsoCfg
