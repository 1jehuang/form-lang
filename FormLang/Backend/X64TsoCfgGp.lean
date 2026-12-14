import FormLang.Backend.X64TsoCfg

/-! Static CFG lowering with **dynamic** GP-relative effective addresses.
Each source load or store retires as the production pair
`lea T,[GP+8*a]; mov` and the address register may hold any runtime value,
including one computed by `add` or loaded from memory. Source word `a` lives at
native byte `GP + 8*a`; scratch `T` and `GP` are reserved and checked unused by
the source. TEST/JZ and LEA/MOV are separate retirements, so a flush or a
peer step can occur between them. Address fit is a per-state hypothesis
(`Safe`), not inferred. -/
namespace FormLang.Backend.X64.TsoCfg.Gp
open Isa Sys.Tso
open TsoRefine (va liftQ view forward publish)

def Mem : TOp → Bool
  | .basic (.ld ..) | .basic (.st ..) => true
  | _ => false

def addr : TOp → Option Nat
  | .basic (.ld _ a) | .basic (.st a _) => some a
  | _ => none

def effectCode : TOp → List XInstr
  | .basic (.ld d a) => [.leaS T GP a, .ld d T]
  | .basic (.st a s) => [.leaS T GP a, .st T s]
  | o => [TsoCfg.effectCode o]

def width : Control.Instr → Nat
  | .effect o => if Mem o then 2 else 1
  | .branchZero .. => 2
  | .jump _ => 1

def offset : List Control.Instr → Nat → Nat
  | _, 0 => 0
  | [], _+1 => 0
  | i::p, k+1 => width i + offset p k

def block (p : List Control.Instr) (pc : Nat) : Control.Instr → List XInstr
  | .effect o => effectCode o
  | .branchZero r target =>
      [.test r, .jz ((offset p target : Int) - (offset p pc + 1))]
  | .jump target => [.jmp ((offset p target : Int) - offset p pc)]

def lowerFrom (p : List Control.Instr) : Nat → List Control.Instr → List XInstr
  | _, [] => []
  | k, i::is => block p k i ++ lowerFrom p (k+1) is

def lower (p : List Control.Instr) := lowerFrom p 0 p

@[simp] theorem block_length (p k i) : (block p k i).length = width i := by
  cases i with
  | effect o =>
    cases o with
    | basic b => cases b <;> rfl
    | _ => rfl
  | _ => rfl

/-- Generic lookup: slot `j` of the block at source PC `pc`. -/
theorem lookup_from (p q : List Control.Instr) (k pc j : Nat) {i}
    (hi : q[pc]? = some i) (hj : j < width i) :
    (lowerFrom p k q)[offset q pc + j]? = (block p (k+pc) i)[j]? := by
  induction q generalizing k pc with
  | nil => simp at hi
  | cons a q ih =>
    cases pc with
    | zero =>
      simp at hi; subst a
      simp only [lowerFrom,offset,Nat.zero_add,Nat.add_zero]
      rw [List.getElem?_append_left (by simpa using hj)]
    | succ pc =>
      simp only [List.getElem?_cons_succ] at hi
      simp only [lowerFrom,offset]
      rw [← block_length p k a,Nat.add_assoc,List.getElem?_append_right (by omega)]
      have sub : (block p k a).length + (offset q pc + j) - (block p k a).length = offset q pc + j := by omega
      rw [sub,ih (k+1) pc hi,show k+1+pc = k+(pc+1) by omega]

theorem offset_next {p : List Control.Instr} {pc i}
    (h : p[pc]? = some i) : offset p (pc+1) = offset p pc + width i := by
  induction p generalizing pc with
  | nil => simp at h
  | cons a p ih =>
    cases pc with
    | zero => simp at h; subst i; simp [offset]
    | succ pc =>
      simp only [List.getElem?_cons_succ] at h
      simpa [offset,Nat.add_assoc] using congrArg (width a + ·) (ih h)

theorem fetch_at {p pc i r b z} (j : Nat) (hi : p[pc]? = some i) (hj : j < width i) :
    fetch ⟨lower p,(offset p pc : Int)+j,r,b,z⟩ = (block p pc i)[j]? := by
  have nonneg : (0 : Int) ≤ (offset p pc : Int)+j := by omega
  have eq : ((offset p pc : Int)+j).toNat = offset p pc + j := by omega
  simp only [fetch,fetchX,nonneg,ite_true,eq,lower]
  simpa using lookup_from p p 0 pc j hi hj

theorem fetch_none {p pc r b z} (hp : p[pc]? = none) :
    fetch ⟨lower p,(offset p pc : Int),r,b,z⟩ = none := by
  have len : p.length ≤ pc := by simpa using hp
  have total : ∀ (q : List Control.Instr) k n, q.length ≤ n →
      (lowerFrom p k q).length ≤ offset q n := by
    intro q
    induction q with
    | nil => intro k n _; simp [lowerFrom]
    | cons a q ih =>
      intro k n hn
      cases n with
      | zero => simp at hn
      | succ n =>
        simp only [lowerFrom,offset,List.length_append,block_length]
        have := ih (k+1) n (by simp at hn; omega)
        omega
  have := total p 0 pc len
  simp only [fetch,fetchX,Int.natCast_nonneg,ite_true,Int.toNat_natCast,lower]
  exact List.getElem?_eq_none (by simpa [lower] using this)

/-- Registers other than the reserved scratch and base agree; GP holds `g`. -/
structure Regs (g : Nat) (r x : Nat → Nat) : Prop where
  base : x GP = g
  data : ∀ a, a ≠ T → a ≠ GP → x a = r a

def free (a : Nat) : Bool := a != T && a != GP

/-- Source never names the reserved scratch or base register. -/
def clean : Control.Instr → Bool
  | .effect (.basic (.li d _)) => free d
  | .effect (.basic (.add d a b)) => free d && free a && free b
  | .effect (.basic (.ld d a)) => free d && free a
  | .effect (.basic (.st a s)) => free a && free s
  | .effect (.basic .fence) | .effect .mfence => true
  | .branchZero r _ => free r
  | .jump _ => true
  | _ => false

private theorem Regs.write {g r x d} (h : Regs g r x) (hd : free d = true) (v) :
    Regs g (upd r d v) (upd x d v) := by
  simp [free] at hd
  refine ⟨by simp [upd,Ne.symm hd.2,h.base],fun a t p => ?_⟩
  by_cases e : a = d <;> simp [upd,e,h.data a t p]

private theorem Regs.scratch {g r x} (h : Regs g r x) (v) : Regs g r (upd x T v) := by
  refine ⟨by simp [upd,show GP ≠ T by decide,h.base],fun a t p => ?_⟩
  simp [upd,t,h.data a t p]

private theorem Regs.get {g r x a} (h : Regs g r x) (ha : free a = true) : x a = r a := by
  simp [free] at ha; exact h.data a ha.1 ha.2

inductive Match (g : Nat) : Control.Cpu → Cpu → Prop where
  | start {p pc r b x z} : p.all clean = true → Regs g r x →
      Match g ⟨p,pc,r,b⟩ ⟨lower p,offset p pc,x,liftQ g b,z⟩
  | tested {p pc r b x a target} : p.all clean = true → Regs g r x →
      p[pc]? = some (.branchZero a target) →
      Match g ⟨p,pc,r,b⟩ ⟨lower p,(offset p pc : Int)+1,x,liftQ g b,decide (r a = 0)⟩
  | addressed {p pc r b x o a z} : p.all clean = true → Regs g r x →
      p[pc]? = some (.effect o) → addr o = some a → x T = va g (r a) →
      Match g ⟨p,pc,r,b⟩ ⟨lower p,(offset p pc : Int)+1,x,liftQ g b,z⟩

def EffectFits (g : Nat) (o : TOp) (r : Nat → Nat) (b : List (Nat × Nat)) (m : Nat → Nat) : Prop :=
  match o with
  | .basic (.li _ n) => n < W64
  | .basic (.add _ a c) => r a + r c < W64
  | .basic (.ld _ a) => va g (r a) + 7 < W64 ∧ readB b m (r a) < W64
  | .basic (.st a s) => va g (r a) + 7 < W64 ∧ r s < W64
  | _ => True

/-- Support and numeric fit at the current source PC, against source memory. -/
def Fits (g : Nat) (t : Control.Cpu) (m : Nat → Nat) : Prop :=
  ∀ o, t.image[t.pc]? = some (.effect o) → Supported o ∧ EffectFits g o t.regs t.buf m

private theorem clean_at {p : List Control.Instr} {pc : Nat} {i} (ok : p.all clean = true)
    (h : p[pc]? = some i) : clean i = true :=
  List.all_eq_true.mp ok i (List.mem_of_getElem? h)

private theorem liftQ_nil {g b} (h : liftQ g b = []) : b = [] := by
  cases b <;> simp_all [liftQ]

private theorem test_flag {g r x a z} (h : Regs g r x) (ha : free a = true) :
    (X64.exec1 (.test a) (flags x z)).zf = decide (r a = 0) := by
  simp [X64.exec1,flags,TsoControl.flags,XSt.r,h.get ha]

private theorem issue_sim {g t u m v} (rel : Match g t u) (ok : Fits g t (view g m))
    (act : Retire u m v) :
    ∃ s, (s = t ∨ Control.Local t (view g m) s (view g m)) ∧ Match g s v := by
  cases rel with
  | @start p pc r b x z cl h =>
    cases hp : p[pc]? with
    | none =>
      have none := fetch_none (r := x) (b := liftQ g b) (z := z) hp
      cases act <;> simp_all
    | some i =>
      have advance := offset_next hp
      have ci := clean_at cl hp
      have f0 := fetch_at (r := x) (b := liftQ g b) (z := z) 0 hp
      simp only [Int.natCast_zero,Int.add_zero] at f0
      cases i with
      | effect o =>
        obtain ⟨support,fit⟩ := ok o hp
        cases o with
        | basic op =>
          cases op <;> simp only [Supported] at support
          all_goals try contradiction
          case li d n =>
            have f := f0 (by simp [width,Mem])
            simp [block,effectCode,TsoCfg.effectCode] at f
            simp [clean] at ci
            cases act with
            | data hf hd =>
              rw [f] at hf; cases hf; cases hd
              simp only [EffectFits] at fit
              refine ⟨_,.inr (.effect hp rfl),?_⟩
              rw [Nat.mod_eq_of_lt fit]
              simpa [advance,width,Mem,Int.natCast_add] using
                Match.start (z := z) (pc := pc+1) cl (h.write ci n)
            | test hf => rw [f] at hf; cases hf
            | branch hf _ => rw [f] at hf; cases hf
            | jump hf _ => rw [f] at hf; cases hf
          case add d a c =>
            have f := f0 (by simp [width,Mem])
            simp [block,effectCode,TsoCfg.effectCode] at f
            simp [clean] at ci
            cases act with
            | data hf hd =>
              rw [f] at hf; cases hf; cases hd
              simp only [EffectFits] at fit
              refine ⟨_,.inr (.effect hp rfl),?_⟩
              dsimp only
              rw [h.get (a := a) (by simp [ci.1.2]),h.get (a := c) (by simp [ci.2]),
                Nat.mod_eq_of_lt fit]
              simpa [advance,width,Mem,Int.natCast_add] using
                Match.start (z := z) (pc := pc+1) cl (h.write (by simp [ci.1.1]) (r a + r c))
            | test hf => rw [f] at hf; cases hf
            | branch hf _ => rw [f] at hf; cases hf
            | jump hf _ => rw [f] at hf; cases hf
          case fence =>
            have f := f0 (by simp [width,Mem])
            simp [block,effectCode,TsoCfg.effectCode] at f
            cases act with
            | data hf hd =>
              rw [f] at hf; cases hf
              generalize eq : liftQ g b = q at hd
              cases hd
              obtain rfl := liftQ_nil eq
              refine ⟨_,.inr (.effect hp rfl),?_⟩
              simpa [advance,width,Mem,Int.natCast_add,liftQ] using
                Match.start (b := []) (z := z) (pc := pc+1) cl h
            | test hf => rw [f] at hf; cases hf
            | branch hf _ => rw [f] at hf; cases hf
            | jump hf _ => rw [f] at hf; cases hf
          case ld d a =>
            have f := f0 (by simp [width,Mem])
            simp [block,effectCode] at f
            simp [clean] at ci
            simp only [EffectFits] at fit
            cases act with
            | data hf hd =>
              rw [f] at hf; cases hf; cases hd
              refine ⟨_,.inl rfl,?_⟩
              refine Match.addressed (a := a) cl (h.scratch _) hp rfl ?_
              simp only [upd,ite_true,h.base,h.get ci.2,va]
              exact Nat.mod_eq_of_lt (by simp only [va] at fit; omega)
            | test hf => rw [f] at hf; cases hf
            | branch hf _ => rw [f] at hf; cases hf
            | jump hf _ => rw [f] at hf; cases hf
          case st a c =>
            have f := f0 (by simp [width,Mem])
            simp [block,effectCode] at f
            simp [clean] at ci
            simp only [EffectFits] at fit
            cases act with
            | data hf hd =>
              rw [f] at hf; cases hf; cases hd
              refine ⟨_,.inl rfl,?_⟩
              refine Match.addressed (a := a) cl (h.scratch _) hp rfl ?_
              simp only [upd,ite_true,h.base,h.get ci.1,va]
              exact Nat.mod_eq_of_lt (by simp only [va] at fit; omega)
            | test hf => rw [f] at hf; cases hf
            | branch hf _ => rw [f] at hf; cases hf
            | jump hf _ => rw [f] at hf; cases hf
        | mfence =>
          have f := f0 (by simp [width,Mem])
          simp [block,effectCode,TsoCfg.effectCode] at f
          cases act with
          | data hf hd =>
            rw [f] at hf; cases hf
            generalize eq : liftQ g b = q at hd
            cases hd
            obtain rfl := liftQ_nil eq
            refine ⟨_,.inr (.effect hp rfl),?_⟩
            simpa [advance,width,Mem,Int.natCast_add,liftQ] using
              Match.start (b := []) (z := z) (pc := pc+1) cl h
          | test hf => rw [f] at hf; cases hf
          | branch hf _ => rw [f] at hf; cases hf
          | jump hf _ => rw [f] at hf; cases hf
        | _ => simp only [Supported] at support
      | branchZero a target =>
        have f := f0 (by simp [width])
        simp [block] at f
        simp [clean] at ci
        cases act with
        | data hf hd => rw [f] at hf; cases hf; cases hd
        | test hf =>
          rw [f] at hf; cases hf
          refine ⟨_,.inl rfl,?_⟩
          rw [test_flag h ci]
          exact Match.tested cl h hp
        | branch hf _ => rw [f] at hf; cases hf
        | jump hf _ => rw [f] at hf; cases hf
      | jump target =>
        have f := f0 (by simp [width])
        simp [block] at f
        cases act with
        | data hf hd => rw [f] at hf; cases hf; cases hd
        | test hf => rw [f] at hf; cases hf
        | branch hf _ => rw [f] at hf; cases hf
        | jump hf hn =>
          rw [f] at hf; cases hf
          simp only [next,Option.some.injEq] at hn
          have eq : (offset p pc : Int) + ((offset p target : Int) - offset p pc) = offset p target := by omega
          rw [eq] at hn
          subst hn
          exact ⟨_,.inr (.jump hp),.start cl h⟩
  | @tested p pc r b x a target cl h hp =>
    have advance := offset_next hp
    have f := fetch_at (r := x) (b := liftQ g b) (z := decide (r a = 0)) 1 hp (by simp [width])
    simp [block] at f
    cases act with
    | data hf hd => rw [f] at hf; cases hf; cases hd
    | test hf => rw [f] at hf; cases hf
    | jump hf _ => rw [f] at hf; cases hf
    | branch hf hn =>
      rw [f] at hf; cases hf
      by_cases e : r a = 0
      · simp [next,flags,TsoControl.flags,e] at hn
        have eq : (offset p pc : Int)+1 + ((offset p target : Int) - (offset p pc+1)) = offset p target := by omega
        rw [eq] at hn
        subst hn
        refine ⟨_,.inr (.branch hp),?_⟩
        simpa [e] using Match.start (pc := target) (b := b) (z := true) cl h
      · simp [next,flags,TsoControl.flags,e] at hn
        subst hn
        have eq : (offset p (pc+1) : Int) = (offset p pc : Int)+1+1 := by
          simp [advance,width,Int.natCast_add]; omega
        refine ⟨_,.inr (.branch hp),?_⟩
        simpa [e,eq] using Match.start (pc := pc+1) (b := b) (z := false) cl h
  | @addressed p pc r b x o a z cl h hp ha addr =>
    have advance := offset_next hp
    have ci := clean_at cl hp
    obtain ⟨support,fit⟩ := ok o hp
    cases o with
    | basic op =>
      cases op <;> simp [Gp.addr] at ha
      case ld d a' =>
        subst ha
        have f := fetch_at (r := x) (b := liftQ g b) (z := z) 1 hp (by simp [width,Mem])
        simp [block,effectCode] at f
        simp [clean] at ci
        simp only [EffectFits] at fit
        cases act with
        | data hf hd =>
          rw [f] at hf; cases hf; cases hd
          dsimp only
          rw [addr,forward,Nat.mod_eq_of_lt fit.2]
          refine ⟨_,.inr (.effect hp rfl),?_⟩
          rw [show (offset p pc : Int) + 1 + 1 = offset p (pc+1) by
            simp [advance,width,Mem,Int.natCast_add]; omega]
          exact Match.start (z := z) (pc := pc+1) cl (h.write ci.1 (readB b (view g m) (r a')))
        | test hf => rw [f] at hf; cases hf
        | branch hf _ => rw [f] at hf; cases hf
        | jump hf _ => rw [f] at hf; cases hf
      case st a' c =>
        subst ha
        have f := fetch_at (r := x) (b := liftQ g b) (z := z) 1 hp (by simp [width,Mem])
        simp [block,effectCode] at f
        simp [clean] at ci
        simp only [EffectFits] at fit
        cases act with
        | data hf hd =>
          rw [f] at hf; cases hf; cases hd
          dsimp only
          rw [addr,h.get ci.2,Nat.mod_eq_of_lt fit.2]
          refine ⟨_,.inr (.effect hp rfl),?_⟩
          have q : liftQ g b ++ [(va g (r a'),r c)] = liftQ g (b ++ [(r a',r c)]) := by
            simp [liftQ]
          rw [q,show (offset p pc : Int) + 1 + 1 = offset p (pc+1) by
            simp [advance,width,Mem,Int.natCast_add]; omega]
          exact Match.start (z := z) (pc := pc+1) cl h
        | test hf => rw [f] at hf; cases hf
        | branch hf _ => rw [f] at hf; cases hf
        | jump hf _ => rw [f] at hf; cases hf
    | _ => simp [Gp.addr] at ha

private theorem liftQ_cons {g b a v rest} (h : liftQ g b = (a,v)::rest) :
    ∃ a0 b0, b = (a0,v)::b0 ∧ a = va g a0 ∧ rest = liftQ g b0 := by
  cases b with
  | nil => simp [liftQ] at h
  | cons w b0 =>
    simp only [liftQ,List.map_cons,List.cons.injEq,Prod.mk.injEq] at h
    obtain ⟨⟨rfl,rfl⟩,rfl⟩ := h
    exact ⟨w.1,b0,rfl,rfl,rfl⟩

/-- A FIFO publication may occur in any phase, including between LEA and MOV. -/
theorem local_sim {g t u m v n} (rel : Match g t u) (ok : Fits g t (view g m))
    (act : Local u m v n) :
    ∃ s, ((s = t ∧ view g n = view g m) ∨ Control.Local t (view g m) s (view g n)) ∧
      Match g s v := by
  cases act with
  | issue act =>
    obtain ⟨s,event,rel⟩ := issue_sim rel ok act
    exact ⟨s,event.imp_left (fun e => ⟨e,rfl⟩),rel⟩
  | @flush p' pc' x a v rest z m =>
    generalize hu : (⟨p',pc',x,(a,v)::rest,z⟩ : Cpu) = u at rel
    cases rel with
    | start cl h =>
      rename_i b _
      simp only [Cpu.mk.injEq] at hu
      obtain ⟨rfl,rfl,rfl,eq,rfl⟩ := hu
      obtain ⟨a0,b0,rfl,rfl,rfl⟩ := liftQ_cons eq.symm
      exact ⟨_,.inr (by rw [publish]; exact .flush),.start cl h⟩
    | tested cl h hp =>
      rename_i b _ _
      simp only [Cpu.mk.injEq] at hu
      obtain ⟨rfl,rfl,rfl,eq,rfl⟩ := hu
      obtain ⟨a0,b0,rfl,rfl,rfl⟩ := liftQ_cons eq.symm
      exact ⟨_,.inr (by rw [publish]; exact .flush),.tested cl h hp⟩
    | addressed cl h hp ha addr =>
      rename_i b _ _ _
      simp only [Cpu.mk.injEq] at hu
      obtain ⟨rfl,rfl,rfl,eq,rfl⟩ := hu
      obtain ⟨a0,b0,rfl,rfl,rfl⟩ := liftQ_cons eq.symm
      exact ⟨_,.inr (by rw [publish]; exact .flush),.addressed cl h hp ha addr⟩

structure Related (g : Nat) (c : Control.Machine) (x : Machine) : Prop where
  mem : c.mem = view g x.mem
  len : c.cpus.length = x.cpus.length
  cpu : ∀ i (hc : i < c.cpus.length) (hx : i < x.cpus.length), Match g c.cpus[i] x.cpus[i]

/-- Native steps interleaved with foreign 64-bit writes to any physical cell. -/
def EnvStep (x y : Machine) : Prop := Step x y ∨ (y.cpus = x.cpus ∧ ∀ a, y.mem a < W64)

/-- Source counterpart: stutter, source step, or a memory-only update. -/
def SourceStep (c d : Control.Machine) : Prop :=
  SampleStep c d ∨ (d.cpus = c.cpus ∧ ∀ a, d.mem a < W64)

/-- Numeric fit at every state of every source trace from `c`. Addresses are
runtime values, so this is an explicit obligation rather than a static check. -/
def Safe (g : Nat) (c : Control.Machine) : Prop :=
  ∀ ds, Prefix.Trace SourceStep c ds → ∀ d ∈ ds, ∀ t ∈ d.cpus, Fits g t d.mem

theorem step_sim {g c x y} (rel : Related g c x) (act : Step x y)
    (ok : ∀ t ∈ c.cpus, Fits g t c.mem) :
    ∃ d, SampleStep c d ∧ Related g d y := by
  obtain ⟨i,hi,u,n,act,rfl⟩ := act
  have hc : i < c.cpus.length := rel.len.symm ▸ hi
  have fit := ok _ (List.getElem_mem hc)
  rw [rel.mem] at fit
  obtain ⟨s,event,h⟩ := local_sim (rel.cpu i hc hi) fit act
  have next : Related g ⟨c.cpus.set i s,view g n⟩ ⟨x.cpus.set i u,n⟩ := by
    refine ⟨rfl,by simp [rel.len],?_⟩
    intro j hj hk
    simp only [List.length_set] at hj hk
    by_cases e : i = j
    · subst j; simpa [hj,hk] using h
    · simp [List.getElem_set_ne e,rel.cpu j hj hk]
  rcases event with ⟨rfl,same⟩ | event
  · have eq : c = ⟨c.cpus.set i c.cpus[i],view g n⟩ := by simp [same,← rel.mem]
    exact ⟨c,.inl rfl,eq.symm ▸ next⟩
  · rw [← rel.mem] at event
    exact ⟨_,.inr ⟨i,hc,s,_,event,rfl⟩,next⟩

theorem env_sim {g x xs} (tr : Prefix.Trace EnvStep x xs) {c}
    (rel : Related g c x) (safe : Safe g c) :
    ∃ cs, Prefix.Trace SourceStep c cs ∧ Prefix.Aligned (Related g) cs xs := by
  induction tr generalizing c with
  | stop => exact ⟨_,.stop _,.cons rel .nil⟩
  | @next x y ys act _ ih =>
    have here : ∀ t ∈ c.cpus, Fits g t c.mem := safe _ (.stop _) c (List.mem_singleton_self _)
    have extend : ∀ {d}, SourceStep c d → Safe g d := by
      intro d e ds run
      intro z hz
      exact safe _ (.next e run) z (List.mem_cons_of_mem _ hz)
    rcases act with act | ⟨cpus,words⟩
    · obtain ⟨d,event,rd⟩ := step_sim rel act here
      obtain ⟨cs,ts,aligned⟩ := ih rd (extend (.inl event))
      exact ⟨c::cs,.next (.inl event) ts,.cons rel aligned⟩
    · let d : Control.Machine := ⟨c.cpus,view g y.mem⟩
      have rd : Related g d y := by
        refine ⟨rfl,by simp [d,cpus,rel.len],fun i hc hx => ?_⟩
        have hx' : i < x.cpus.length := cpus ▸ hx
        simpa [d,cpus] using rel.cpu i hc hx'
      have event : SourceStep c d := .inr ⟨rfl,fun a => words _⟩
      obtain ⟨cs,ts,aligned⟩ := ih rd (extend event)
      exact ⟨c::cs,.next event ts,.cons rel aligned⟩

/-- Initial native register file: source registers plus `GP = g`. -/
def initRegs (g : Nat) (r : Nat → Nat) (q : Nat) : Nat := if q = GP then g else r q

def compileCpu (g : Nat) (t : Control.Cpu) : Cpu :=
  ⟨lower t.image,offset t.image t.pc,initRegs g t.regs,liftQ g t.buf,false⟩

def compileMachine (g : Nat) (c : Control.Machine) (m : Nat → Nat) : Machine :=
  ⟨c.cpus.map (compileCpu g),m⟩

def Admitted (c : Control.Machine) : Prop := ∀ t ∈ c.cpus, t.image.all clean = true

theorem compile_related {g c m} (ok : Admitted c) (mem : c.mem = view g m) :
    Related g c (compileMachine g c m) := by
  refine ⟨mem,by simp [compileMachine],?_⟩
  intro i hi hx
  have regs : Regs g c.cpus[i].regs (initRegs g c.cpus[i].regs) :=
    ⟨by simp [initRegs],fun a _ p => by simp [initRegs,p]⟩
  simpa [compileMachine,compileCpu] using
    Match.start (pc := c.cpus[i].pc) (b := c.cpus[i].buf) (z := false)
      (ok _ (List.getElem_mem hi)) regs

/-- Every native trace, with dynamic GP-relative addresses and arbitrary
foreign physical writes, has one source trace observing the same memory
through `view g`, registers outside `T`/`GP` and FIFOs through `liftQ g`. -/
theorem compile_trace {g c m xs} (ok : Admitted c) (mem : c.mem = view g m) (safe : Safe g c)
    (tr : Prefix.Trace EnvStep (compileMachine g c m) xs) :
    ∃ cs, Prefix.Trace SourceStep c cs ∧ Prefix.Aligned (Related g) cs xs :=
  env_sim tr (compile_related ok mem) safe

/-- Discharge `Safe` from any inductive invariant implying fit. -/
theorem safe_of_inv {g c} (I : Control.Machine → Prop) (init : I c)
    (step : ∀ {d e}, I d → SourceStep d e → I e)
    (fit : ∀ {d}, I d → ∀ t ∈ d.cpus, Fits g t d.mem) : Safe g c := by
  intro ds run
  induction run with
  | stop => intro d hd; cases List.mem_singleton.mp hd; exact fit init
  | next e _ ih =>
    intro d hd
    rcases List.mem_cons.mp hd with rfl | hd
    · exact fit init
    · exact ih (step init e) d hd

end FormLang.Backend.X64.TsoCfg.Gp
