import FormLang.Sys.TsoRepair
import FormLang.Backend.X64Proof

/-! Concurrent interpretation of lowered body suffixes. Native addresses are
byte addresses, not Isa word indices. No paging, wrapper or instruction fetch. -/
namespace FormLang.Backend.X64.TsoRefine
open Isa Sys.Tso
abbrev File := Nat → Nat
abbrev Queue := List (Nat × Nat)

structure Cpu where
  code : List XInstr
  regs : File
  buf : Queue := []

structure Machine where
  cpus : List Cpu
  mem : File

inductive Retire : Cpu → File → Cpu → Prop where
  | imm {p r b m d n} : Retire ⟨.movI d n :: p,r,b⟩ m ⟨p,upd r d (n % W64),b⟩
  | add {p r b m d a x} : Retire ⟨.lea d a x :: p,r,b⟩ m ⟨p,upd r d ((r a + r x) % W64),b⟩
  | addr {p r b m d a x} : Retire ⟨.leaS d a x :: p,r,b⟩ m ⟨p,upd r d ((r a + 8*r x) % W64),b⟩
  | load {p r b m d a} : Retire ⟨.ld d a :: p,r,b⟩ m ⟨p,upd r d (readB b m (r a) % W64),b⟩
  | store {p r b m a x} : Retire ⟨.st a x :: p,r,b⟩ m ⟨p,r,b ++ [(r a,r x % W64)]⟩
  | fence {p r m} : Retire ⟨.mfence :: p,r,[]⟩ m ⟨p,r,[]⟩

inductive Local : Cpu → File → Cpu → File → Prop where
  | issue {x m y} : Retire x m y → Local x m y m
  | flush {p r b a v m} : Local ⟨p,r,(a,v)::b⟩ m ⟨p,r,b⟩ (upd m a v)

inductive Run : Machine → Machine → Prop where
  | refl {c} : Run c c
  | step {xs m y n d} {i : Nat} (hi : i < xs.length) (act : Local xs[i] m y n)
      (tail : Run ⟨xs.set i y,n⟩ d) : Run ⟨xs,m⟩ d

def Done (x : Machine) := ∀ t ∈ x.cpus, t.code = [] ∧ t.buf = []

def va (g a : Nat) := g + 8*a
def liftQ (g : Nat) (b : Queue) : Queue := b.map fun w => (va g w.1,w.2)
def view (g : Nat) (m : File) : File := fun a => m (va g a)

private theorem forward (g a : Nat) (b : Queue) (m : File) :
    readB (liftQ g b) m (va g a) = readB b (view g m) a := by
  unfold readB liftQ
  rw [List.foldl_map]
  simp [va,view,show ∀ i j : Nat, 8*i = 8*j ↔ i = j by intros; omega]

private theorem publish (g a v : Nat) (m : File) :
    view g (upd m (va g a) v) = upd (view g m) a v := by
  funext i
  simp [view,upd,va,show ∀ i j : Nat, 8*i = 8*j ↔ i = j by intros; omega]

/-- Only numeric checks on source heads. No condition on native traces. -/
def fits (g : Nat) (m : File) (t : Th) : Bool :=
  match t.prog with
  | .basic (.ld _ a) :: _ => decide (va g (t.regs a) + 7 < W64 ∧ readB t.buf m (t.regs a) < W64)
  | .basic (.st a s) :: _ => decide (va g (t.regs a) + 7 < W64 ∧ t.regs s < W64)
  | .basic (.add _ a x) :: _ => decide (t.regs a + t.regs x < W64)
  | _ => true

def Safe (g : Nat) (c : Cfg) := ∀ d, Reach c d → ∀ t ∈ d.ths, fits g d.mem t = true

def supported : TOp → Bool
  | .basic (.li ..) | .basic (.add ..) | .basic (.ld ..) | .basic (.st ..) | .basic .fence => true
  | _ => false

structure Homes (g : Nat) (r x : File) : Prop where
  base : x GP = g
  reg : ∀ {a q}, homeO a = some q → x q = r a

private theorem Homes.scratch {g r x} (h : Homes g r x) (v) : Homes g r (upd x T v) := by
  refine ⟨h.base,?_⟩
  intro a q e
  simp [upd,(homeO_ne e).2.2.2.1,h.reg e]

private theorem Homes.write {g r x a q} (h : Homes g r x) (e : homeO a = some q) (v) :
    Homes g (upd r a v) (upd x q v) := by
  refine ⟨by simp [upd,Ne.symm (homeO_ne e).2.2.2.2,h.base],?_⟩
  intro b p f
  have iff : p = q ↔ b = a := by
    constructor
    · rintro rfl; exact homeO_inj f e
    · rintro rfl; exact Option.some.inj (f.symm.trans e)
  simp [upd,iff,h.reg f]

/-- At a boundary, or exactly one scaled LEA into a memory operation. -/
inductive Phase (g : Nat) (r x : File) : List TOp → List XInstr → Prop where
  | start {p c} : TsoCheck.lower p = some c → Phase g r x p c
  | load {p c d a q} : TsoCheck.lower p = some c → homeO d = some q → x T = va g (r a) →
      Phase g r x (.basic (.ld d a)::p) (.ld q T::c)
  | store {p c a s q} : TsoCheck.lower p = some c → homeO s = some q → x T = va g (r a) →
      Phase g r x (.basic (.st a s)::p) (.st T q::c)

structure Match (g : Nat) (t : Th) (u : Cpu) : Prop where
  domain : t.prog.all supported
  homes : Homes g t.regs u.regs
  queue : u.buf = liftQ g t.buf
  phase : Phase g t.regs u.regs t.prog u.code

private theorem splitLower {o p c} (h : TsoCheck.lower (.basic o::p) = some c) :
    ∃ l k, lowerB o = .ok l ∧ TsoCheck.lower p = some k ∧ c = l ++ k := by
  cases e : lowerB o <;> cases f : TsoCheck.lower p <;> simp [TsoCheck.lower,e,f,Except.toOption] at h
  exact ⟨_,_,rfl,rfl,h.symm⟩

private theorem issue_sim {g t u m y} (rel : Match g t u) (ok : fits g (view g m) t)
    (step : Retire u m y) : ∃ s, (s = t ∨ TStep t (view g m) s (view g m)) ∧ Match g s y := by
  rcases t with ⟨p,r,b⟩
  rcases u with ⟨c,x,z⟩
  obtain ⟨dom,h,eq,ph⟩ := rel
  dsimp only at dom h eq ph
  subst z
  cases ph with
  | load lo hd addr =>
    cases step
    simp [fits] at ok
    simp only [addr,forward,Nat.mod_eq_of_lt ok.2]
    exact ⟨_,.inr (.exec rfl), (Bool.and_eq_true_iff.mp (List.all_cons ▸ dom)).2,h.write hd _,rfl,.start lo⟩
  | store lo hs addr =>
    cases step
    simp [fits] at ok
    simp only [addr,h.reg hs,Nat.mod_eq_of_lt ok.2]
    exact ⟨_,.inr (.exec rfl), (Bool.and_eq_true_iff.mp (List.all_cons ▸ dom)).2,h,by simp [liftQ],.start lo⟩
  | start lo =>
    cases p with
    | nil => simp [TsoCheck.lower] at lo; subst c; cases step
    | cons o p =>
      have tail := (Bool.and_eq_true_iff.mp (List.all_cons ▸ dom)).2
      have head := (Bool.and_eq_true_iff.mp (List.all_cons ▸ dom)).1
      cases o with
      | basic op =>
        obtain ⟨l,k,e,f,rfl⟩ := splitLower lo
        cases op with
        | ld d a =>
          obtain ⟨qd,qa,hd,ha,rfl⟩ := lowerB_ld e
          cases step
          simp [fits] at ok
          refine ⟨_,.inl rfl,dom,h.scratch _,rfl,.load f hd ?_⟩
          simp [upd,h.base,h.reg ha]
          exact Nat.mod_eq_of_lt (show va g (r a) < W64 by omega)
        | st a s =>
          obtain ⟨qa,qs,ha,hs,rfl⟩ := lowerB_st e
          cases step
          simp [fits] at ok
          refine ⟨_,.inl rfl,dom,h.scratch _,rfl,.store f hs ?_⟩
          simp [upd,h.base,h.reg ha]
          exact Nat.mod_eq_of_lt (show va g (r a) < W64 by omega)
        | li d n =>
          obtain ⟨hn,q,hd,rfl⟩ := lowerB_li e
          cases step
          rw [Nat.mod_eq_of_lt (show n < W64 from hn)]
          exact ⟨_,.inr (.exec rfl),tail,h.write hd _,rfl,.start f⟩
        | add d a i =>
          obtain ⟨qd,qa,qi,hd,ha,hi,rfl⟩ := lowerB_add e
          cases step
          simp [fits] at ok
          rw [h.reg ha,h.reg hi,Nat.mod_eq_of_lt ok]
          exact ⟨_,.inr (.exec rfl),tail,h.write hd _,rfl,.start f⟩
        | fence =>
          obtain rfl := lowerB_fence e
          cases b <;> cases step
          exact ⟨_,.inr (.exec rfl),tail,h,rfl,.start f⟩
        | _ => contradiction
      | _ => contradiction

/-- A flush can also occur between LEA and MOV. -/
theorem local_sim {g t u m y n} (rel : Match g t u) (ok : fits g (view g m) t)
    (step : Local u m y n) :
    ∃ s, ((s = t ∧ n = m) ∨ TStep t (view g m) s (view g n)) ∧ Match g s y := by
  cases step with
  | issue act =>
    obtain ⟨s,a,b⟩ := issue_sim rel ok act
    exact ⟨s,a.imp_left (fun e => ⟨e,rfl⟩),b⟩
  | flush =>
    rcases t with ⟨p,r,_ | ⟨⟨a,v⟩,b⟩⟩
    · cases rel.queue
    obtain ⟨dom,h,e,ph⟩ := rel
    simp [liftQ] at e
    obtain ⟨⟨rfl,rfl⟩,rfl⟩ := e
    rw [publish]
    exact ⟨_,.inr .flush,dom,h,rfl,ph⟩

structure Related (g : Nat) (c : Cfg) (x : Machine) : Prop where
  mem : c.mem = view g x.mem
  len : c.ths.length = x.cpus.length
  cpu : ∀ (i : Nat) (hc : i < c.ths.length) (hx : i < x.cpus.length), Match g c.ths[i] x.cpus[i]

/-- Entry requires entire lowered bodies, never mid-instruction phases. -/
structure Entry (g : Nat) (c : Cfg) (x : Machine) : Prop extends Related g c x where
  aligned : g % 8 = 0
  base : g < W64
  body : ∀ (i : Nat) (hc : i < c.ths.length) (hx : i < x.cpus.length),
    TsoCheck.lower c.ths[i].prog = some x.cpus[i].code

private theorem replaceCPU {g c xs m y n s} (rel : Related g c ⟨xs,m⟩)
    {i : Nat} (h : Match g s y) :
    Related g ⟨c.ths.set i s,view g n⟩ ⟨xs.set i y,n⟩ := by
  have l : c.ths.length = xs.length := rel.len
  refine ⟨rfl,by simp [l],?_⟩
  intro j hj hk
  simp only [List.length_set] at hj hk
  by_cases e : i = j
  · subst j; simpa [hj,hk] using h
  · simp [List.getElem_set_ne e,rel.cpu j hj hk]

/-- Arbitrary finite prefixes, including partially executed memory ops. -/
theorem simulate {g c x y} (run : Run x y) (rel : Related g c x) (safe : Safe g c) :
    ∃ d, Reach c d ∧ Related g d y := by
  induction run generalizing c with
  | refl => exact ⟨_,.refl _,rel⟩
  | @step xs m u n y i hi act _ ih =>
    rcases c with ⟨ts,k⟩
    have l : ts.length = xs.length := rel.len
    have e : k = view g m := rel.mem
    subst k
    have ht : i < ts.length := l.symm ▸ hi
    obtain ⟨s,a,h⟩ := local_sim (rel.cpu i ht hi) (safe _ (.refl _) _ (List.getElem_mem ht)) act
    have next := replaceCPU (n := n) (i := i) rel h
    rcases a with ⟨rfl,rfl⟩ | ev
    · simp at next
      exact ih next safe
    · have st : Step ⟨ts,view g m⟩ ⟨ts.set i s,view g n⟩ := ⟨i,ht,s,_,ev,rfl⟩
      obtain ⟨d,r,b⟩ := ih next (fun z rz => safe z (.step st rz))
      exact ⟨d,.step st r,b⟩

/-- No unsupported head or blocked fence can strand an unfinished CPU. -/
theorem progress {g t u} (h : Match g t u) (m : File) :
    (u.code = [] ∧ u.buf = []) ∨ ∃ v n, Local u m v n := by
  rcases u with ⟨code,x,_ | ⟨⟨a,v⟩,b⟩⟩
  · obtain ⟨dom,_,_,phase⟩ := h
    dsimp only at phase
    generalize t.prog = p at phase dom
    cases phase with
    | load => exact .inr ⟨_,_,.issue .load⟩
    | store => exact .inr ⟨_,_,.issue .store⟩
    | start lo =>
      cases p with
      | nil => simp [TsoCheck.lower] at lo; exact .inl ⟨lo,rfl⟩
      | cons o p =>
        right
        cases o with
        | basic op =>
          obtain ⟨l,k,e,_,rfl⟩ := splitLower lo
          cases op with
          | ld => obtain ⟨_,_,_,_,rfl⟩ := lowerB_ld e; exact ⟨_,_,.issue .addr⟩
          | st => obtain ⟨_,_,_,_,rfl⟩ := lowerB_st e; exact ⟨_,_,.issue .addr⟩
          | li => obtain ⟨_,_,_,rfl⟩ := lowerB_li e; exact ⟨_,_,.issue .imm⟩
          | add => obtain ⟨_,_,_,_,_,_,rfl⟩ := lowerB_add e; exact ⟨_,_,.issue .add⟩
          | fence => obtain rfl := lowerB_fence e; exact ⟨_,_,.issue .fence⟩
          | _ => simp [supported] at dom
        | _ => simp [supported] at dom
  · exact .inr ⟨_,_,.flush⟩

/-- In particular a finite maximal native execution is drained. -/
theorem maximal_done {g c x y} (entry : Entry g c x) (safe : Safe g c) (run : Run x y)
    (stop : ∀ u ∈ y.cpus, ∀ v n, ¬ Local u y.mem v n) : Done y := by
  obtain ⟨_,_,rel⟩ := simulate run entry.toRelated safe
  intro u hu
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hu
  rcases progress (rel.cpu i (rel.len.symm ▸ hi) hi) y.mem with done | ⟨v,n,a⟩
  · exact done
  · exact False.elim (stop _ (List.getElem_mem hi) v n a)

theorem finished {g c x} (rel : Related g c x) (fin : Done x) : Final c := by
  apply List.all_eq_true.mpr
  intro t ht
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp ht
  have hx : i < x.cpus.length := rel.len ▸ hi
  obtain ⟨code,buf⟩ := fin _ (List.getElem_mem hx)
  obtain ⟨dom,_,eq,ph⟩ := rel.cpu i hi hx
  rw [buf] at eq
  have empty : c.ths[i].buf = [] := by simpa [liftQ] using eq.symm
  rw [code] at ph
  simp only [empty,List.isEmpty_nil,Bool.and_true,List.isEmpty_iff]
  generalize c.ths[i].prog = p at ph dom ⊢
  cases ph with
  | start lo =>
    cases p with
    | nil => rfl
    | cons o p =>
      cases o with
      | basic op =>
        obtain ⟨l,k,e,_,a⟩ := splitLower lo
        simp at a
        rw [a.1] at e
        cases op with
        | ld => obtain ⟨_,_,_,_,h⟩ := lowerB_ld e; contradiction
        | st => obtain ⟨_,_,_,_,h⟩ := lowerB_st e; contradiction
        | li => obtain ⟨_,_,_,h⟩ := lowerB_li e; contradiction
        | add => obtain ⟨_,_,_,_,_,_,h⟩ := lowerB_add e; contradiction
        | fence => cases lowerB_fence e
        | _ => simp [supported] at dom
      | _ => simp [supported] at dom

theorem compiled_sc {g c x y} (entry : Entry g c x) (safe : Safe g c)
    (image : Th → List UInt8) (admit : ∀ t ∈ c.ths, t.buf = [] ∧ TsoCheck.admit t.prog (image t))
    (run : Run x y) (fin : Done y) : ∃ d, SC.Runs c d ∧ Final d ∧ Related g d y := by
  obtain ⟨d,r,b⟩ := simulate run entry.toRelated safe
  have f := finished b fin
  exact ⟨d,(TsoCheck.admitted_sc image admit f).mp r,f,b⟩

private theorem straight {p c} (dom : p.all supported) (lo : TsoCheck.lower p = some c)
    (i : XInstr) (hi : i ∈ c) (z : Int) : withRel z i = i := by
  induction p generalizing c with
  | nil => simp [TsoCheck.lower] at lo; simp [lo] at hi
  | cons o p ih =>
    simp only [List.all_cons,Bool.and_eq_true] at dom
    cases o with
    | basic b =>
      obtain ⟨l,k,e,f,rfl⟩ := splitLower lo
      rcases List.mem_append.mp hi with h|h
      · cases b with
        | ld => obtain ⟨_,_,_,_,rfl⟩ := lowerB_ld e; simp at h; rcases h with rfl|rfl <;> rfl
        | st => obtain ⟨_,_,_,_,rfl⟩ := lowerB_st e; simp at h; rcases h with rfl|rfl <;> rfl
        | li => obtain ⟨_,_,_,rfl⟩ := lowerB_li e; simp at h; subst i; rfl
        | add => obtain ⟨_,_,_,_,_,_,rfl⟩ := lowerB_add e; simp at h; subst i; rfl
        | fence => obtain rfl := lowerB_fence e; simp at h; subst i; rfl
        | _ => simp [supported] at dom
      · exact ih dom.2 f h
    | _ => simp [supported] at dom

def Decodes (bytes : List UInt8) (code : List XInstr) :=
  bytes.length = bpos code code.length ∧ ∀ k (hk : k < code.length),
    dec ((bytes.map UInt8.toNat).drop (bpos code k)) = some (code[k],blen code[k])

theorem Entry.decode {g c x} (h : Entry g c x) (i : Nat) (hc : i < c.ths.length)
    (hx : i < x.cpus.length) {bytes} (ok : TsoCheck.admit c.ths[i].prog bytes) :
    Decodes bytes x.cpus[i].code := by
  obtain ⟨code,lo,len,decodes⟩ := TsoCheck.admitted_decode ok
  have eq := Option.some.inj (lo.symm.trans (h.body i hc hx))
  subst code
  refine ⟨len,fun k hk => ?_⟩
  rw [(decodes k hk).1,straight (h.cpu i hc hx).domain lo _ (List.getElem_mem hk)]

/-- The SC program here is the *repaired* one. The decoding and concurrent
execution refer to exactly the same native CPUs. -/
theorem repaired_sc {g c x y} (entry : Entry g c x) (safe : Safe g c)
    (src : Th → Sys.Sys Unit) (image : Th → List UInt8)
    (built : ∀ t ∈ c.ths, t.buf = [] ∧ ∃ q, SC.Repair.build (src t) = some (q,image t) ∧
      t.prog = q.map TOp.basic) (run : Run x y) (fin : Done y) :
    (∀ i (hc : i < c.ths.length) (hx : i < x.cpus.length), Decodes (image c.ths[i]) x.cpus[i].code) ∧
    ∃ d, SC.Runs c d ∧ Final d ∧ Related g d y := by
  have ok : ∀ t ∈ c.ths, t.buf = [] ∧ TsoCheck.admit t.prog (image t) := by
    intro t ht
    obtain ⟨e,q,b,p⟩ := built t ht
    exact ⟨e,p.symm ▸ (SC.Repair.build_spec b).2.2⟩
  exact ⟨fun i hc hx => entry.decode i hc hx (ok _ (List.getElem_mem hc)).2,
    compiled_sc entry safe image ok run fin⟩

/-- Small programs can discharge numeric safety by exhaustive source enumeration. -/
theorem safe_of_check {g c}
    (ok : (reachList (measure c) c).all (fun d => d.ths.all (fits g d.mem))) : Safe g c := by
  intro d r t ht
  exact List.all_eq_true.mp (List.all_eq_true.mp ok d (reach_mem_reachList r _ (Nat.le_refl _))) t ht

namespace SB

def barrier (on : Bool) : List TOp := if on then [.basic .fence] else []

def initial (q : Nat) := if q = GP then 4096 else if q = 2 ∨ q = 1 then 1 else 0

def cpu (p : List TOp) : Cpu := ⟨(TsoCheck.lower p).getD [],initial,[]⟩

def pair (a b : Bool) : Machine :=
  ⟨[cpu ([stX] ++ barrier a ++ [ldY 4]),cpu ([stY] ++ barrier b ++ [ldX 4])],fun _ => 0⟩

private theorem homes : Homes 4096 r0 initial := by
  refine ⟨rfl,?_⟩
  intro a q h
  unfold homeO at h
  split at h <;> cases h <;> rfl

theorem compiled (a b : Bool) : Entry 4096 (sb (barrier a) (barrier b)) (pair a b) := by
  refine ⟨⟨rfl,rfl,?_⟩,rfl,by decide,?_⟩
  · intro i hi hx
    change i < 2 at hi
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl|rfl <;> cases a <;> cases b <;> exact ⟨rfl,homes,rfl,.start rfl⟩
  · intro i hi hx
    change i < 2 at hi
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl|rfl <;> cases a <;> cases b <;> rfl

def result (x : Machine) (i : Nat) := (x.cpus.getD i ⟨[],initial,[]⟩).regs 8

set_option maxHeartbeats 2000000 in
theorem fenced {y} (run : Run (pair true true) y) (fin : Done y) :
    ¬ (result y 0 = 0 ∧ result y 1 = 0) := by
  have safe : Safe 4096 (sb (barrier true) (barrier true)) := safe_of_check (by decide +kernel)
  obtain ⟨d,r,rel⟩ := simulate run (compiled true true).toRelated safe
  have l : y.cpus.length = 2 := by
    suffices ∀ x z, Run x z → z.cpus.length = x.cpus.length from this _ _ run
    intro x z h
    induction h with
    | refl => rfl
    | step _ _ _ ih => simpa using ih
  have n := rel.len.trans l
  have eq (i : Nat) (hi : i < 2) : result y i = reg d i 4 := by
    have hy : i < y.cpus.length := by omega
    have hd : i < d.ths.length := by omega
    simpa [result,reg,List.getD,List.getElem?_eq_getElem hy,List.getElem?_eq_getElem hd] using
      (rel.cpu i hd hy).homes.reg (a := 4) (q := 8) rfl
  rw [eq 0 (by decide),eq 1 (by decide)]
  exact sb_sysfence_forbidden d r (finished rel fin)

/-- The mutant removes exactly CPU 1's MFENCE, leaving both MOVs and LEAs. -/
theorem deletion :
    (pair true true).cpus[1].code = [.leaS T GP 2,.st T 1,.mfence,.leaS T GP 6,.ld 8 T] ∧
    (pair true false).cpus[1].code = [.leaS T GP 2,.st T 1,.leaS T GP 6,.ld 8 T] := by
  exact ⟨rfl,rfl⟩

private theorem left {u v w m n y} (act : Local u m w n) (tail : Run ⟨[w,v],n⟩ y) :
    Run ⟨[u,v],m⟩ y := .step (i := 0) (by simp) act tail
private theorem right {u v w m n y} (act : Local v m w n) (tail : Run ⟨[u,w],n⟩ y) :
    Run ⟨[u,v],m⟩ y := .step (i := 1) (by simp) act tail

/-- Concrete native execution, not inferred from source reachability. -/
theorem mutant : ∃ y, Run (pair true false) y ∧ Done y ∧ result y 0 = 0 ∧ result y 1 = 0 ∧
    y.mem 4096 = 1 ∧ y.mem 4104 = 1 := by
  refine ⟨_,left (.issue .addr) <| right (.issue .addr) <|
    left (.issue .store) <| right (.issue .store) <|
    right (.issue .addr) <| right (.issue .load) <|
    left .flush <| left (.issue .fence) <| left (.issue .addr) <|
    left (.issue .load) <| right .flush .refl,?_,rfl,rfl,rfl,rfl⟩
  simp [Done]

/-- A drained, successful fenced run with CPU 1 flushing between CPU 0's
LEA and MOV. -/
theorem witness : ∃ y, Run (pair true true) y ∧ Done y ∧ result y 0 = 1 ∧ result y 1 = 1 := by
  refine ⟨_,left (.issue .addr) <| left (.issue .store) <|
    right (.issue .addr) <| right (.issue .store) <|
    left .flush <| left (.issue .fence) <| left (.issue .addr) <|
    right .flush <| left (.issue .load) <| right (.issue .fence) <|
    right (.issue .addr) <| right (.issue .load) .refl,?_,rfl,rfl⟩
  simp [Done]

end SB
end FormLang.Backend.X64.TsoRefine
