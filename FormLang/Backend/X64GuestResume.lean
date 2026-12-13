import FormLang.Backend.X64GuestLow

/-! Preemption at instruction boundaries inside the lowered guest, through the
boundary before RET. PCs index `guestProgram`, not bytes. The reference alone
tracks the cursor budget. The interrupted run can lose even the cursor's old
count during a lowered decrement, provided its live temporaries survive.

A real handler must also restore the byte RIP and executable image corresponding
to this PC, arrange the translation (including after invalidation), and enforce
private data isolation. This does not verify trap entry, saving or restoring,
page tables, scheduling fairness, concurrent instruction fetch, or any wrapper
ABI obligations such as preserving the stack and callee-saved registers. -/
namespace FormLang.Backend.X64.Guest.Resume
open Isa Sys KInvoke KService KBootPages Placement PairedService Low

-- Count the cursor increment before the saturating decrement commits. Invalid
-- opcodes may clear the count, so the budget is an inequality.
private def Budget (t : Tenant) (n : Nat) (pc : Int) (x : XSt) : Prop :=
  x.r 15 = 0 ∧ (pc ≠ 0 → x.r 0 = 1) ∧ cursor t ≤ x.r 6 ∧
  x.r 6 + x.r 2 ≤ cursor t + n + (if 12 ≤ pc ∧ pc ≤ 16 then 1 else 0) ∧
  (pc = 6 → x.zf = decide (x.r 2 = 0)) ∧
  (7 ≤ pc ∧ pc ≤ 16 → x.r 2 ≠ 0) ∧
  (pc = 10 → x.r 14 = 8 * x.r 6) ∧
  (13 ≤ pc ∧ pc ≤ 14 → x.r 14 = x.r 2) ∧
  (pc = 15 → x.cf = false) ∧ (15 ≤ pc ∧ pc ≤ 16 → x.r 14 + 1 = x.r 2)

-- Factor out the physical address and word. `realize` proves these are common
-- to both executions, not supplied by the handler.
private def effect (i : XInstr) (x : XSt) (v : Nat × Nat) : XSt :=
  match i with
  | .ld d a =>
    let m := { x.m with psc := X86.fillPsc x.m (x.r a), dc := X86.dcAcc x.m (x.r a) v.1 }
    ({ x with m } : XSt).set d v.2
  | _ => exec1 i x

private def Local (pc : Int) (i : XInstr) : Prop :=
  ∀ t n x v p, n ≤ 256 → Budget t n pc x → next i pc x = some p →
    Budget t n p (effect i x v)

private def Check : Nat → List XInstr → Prop
  | _, [] => True
  | k, i :: l => Local k i ∧ Check (k+1) l

private theorem dec {a : Nat} (ha : a ≠ 0) (hb : a ≤ 257) : wr ((a : Int) - 1) + 1 = a := by
  unfold wr
  rw [Int.emod_eq_of_lt (by omega) (by omega)]
  omega

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem checked : Check 0 guestProgram := by
  change Check 0 [
    .movI 0 1, .movI 10 255, .movI 8 1, .movI 9 0, .lea 9 7 9,
    .test 2, .jz 62, .test 1, .jz 56, .leaS 14 15 6,
    .ld 11 14, .lea 6 6 0, .movR 14 2, .zero 13, .subR 14 0,
    .cmovb 14 13, .movR 2 14, .movR 14 1, .zero 13, .subR 14 0,
    .cmovb 14 13, .movR 1 14, .test 11, .jz 40, .movR 14 11,
    .zero 13, .subR 14 0, .cmovb 14 13, .movR 11 14, .test 11,
    .jz 22, .movR 14 11, .zero 13, .subR 14 0, .cmovb 14 13,
    .movR 11 14, .test 11, .jz 5, .movI 2 0, .movI 8 0,
    .movI 9 0, .jmp 10, .test 9, .jz 7, .movR 14 9,
    .zero 13, .subR 14 0, .cmovb 14 13, .movR 9 14, .jmp 2,
    .movI 9 255, .jmp 11, .movR 14 10, .zero 13, .subR 14 9,
    .cmovb 14 13, .movR 3 14, .test 3, .jz 3, .lea 9 9 0,
    .jmp 2, .movI 9 0, .jmp 1, .jmp 4, .movI 2 0,
    .movI 8 0, .movI 9 0, .jmp (-62), .ret]
  repeat' first | exact True.intro | apply And.intro
  all_goals
    intro t n x v p hn h hp
    simp [next] at hp
    try split at hp
    all_goals subst p
    all_goals simp [Budget,effect,exec1,x86_mov,x86_add,XSt.set,XSt.r,X86.upd] at h ⊢
    all_goals try split
    all_goals try simp [X86.upd]
    all_goals try omega
  · exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2,rfl⟩
  · refine ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,?_⟩
    rename_i hz
    intro e; exact hz (h.2.2.2.2.trans (decide_eq_true e))
  · obtain ⟨a,b,c,d,e,f⟩ := h
    refine ⟨a,b,c,d,e,decide_eq_false (by omega),?_⟩
    rw [f,b]; exact dec e (by omega)
  · simp_all

private theorem lookup {l k j i} (h : Check k l) (f : l[j]? = some i) : Local ↑(k+j) i := by
  induction l generalizing k j with
  | nil => simp at f
  | cons a l ih =>
    cases j with
    | zero => simp at f; subst i; exact h.1
    | succ j =>
      rw [show k + j.succ = k+1+j by omega]
      exact ih h.2 (by simpa using f)

/-- Static live-ins for the body reply. Checked below, including both edges of
all branches. Neither a wrapper stack pointer nor DF is an input to this slice. -/
def live (pc : Int) : List Nat := match pc.toNat with
  | 0 => [1,2,6,7,15]
  | 1 => [0,1,2,6,7,15]
  | 2 => [0,1,2,6,7,10,15]
  | 3 => [0,1,2,6,7,8,10,15]
  | 4 => [0,1,2,6,7,8,9,10,15]
  | 10 | 25 | 28 | 32 | 35 | 53 | 56 => [0,1,2,6,8,9,10,14,15]
  | 11 | 12 | 17 | 22 | 23 | 24 | 29 | 30 | 31 | 36 => [0,1,2,6,8,9,10,11,15]
  | 13 | 16 => [0,1,6,8,9,10,11,14,15]
  | 14 | 15 => [0,1,6,8,9,10,11,13,14,15]
  | 18 | 21 => [0,2,6,8,9,10,11,14,15]
  | 19 | 20 => [0,2,6,8,9,10,11,13,14,15]
  | 26 | 27 | 33 | 34 | 54 | 55 => [0,1,2,6,8,9,10,13,14,15]
  | 38 | 64 => [0,1,6,10,15]
  | 39 | 65 => [0,1,2,6,10,15]
  | 40 | 50 | 61 | 66 => [0,1,2,6,8,10,15]
  | 45 | 48 => [0,1,2,6,8,10,14,15]
  | 46 | 47 => [0,1,2,6,8,10,13,14,15]
  | 57 => [0,1,2,3,6,8,9,10,15]
  | 68 => [8,9]
  | _ => [0,1,2,6,8,9,10,15]

def carry (p : Int) := [15,20,27,34,47,55].contains p
def zero (p : Int) := [6,8,23,30,37,43,58].contains p

structure Frame (pc : Int) (x y : XSt) : Prop where
  reg : ∀ r ∈ live pc, x.r r = y.r r
  cf : carry pc → x.cf = y.cf
  zf : zero pc → x.zf = y.zf

private def flow (p q : Int) (d : Nat) :=
  (live q).all fun r => r == d || (live p).contains r

-- 16 is a sentinel for no write (not live at any site).
private def plain (p q : Int) (d : Nat) :=
  flow p q d && !(carry q) && !(zero q)

private def valid (p : Int) (i : XInstr) : Bool :=
  let has := (live p).contains
  let put := plain p (p+1)
  match i with
  | .movI d _ | .zero d => put d
  | .movR d a => has a && put d
  | .lea d a b | .leaS d a b => has a && has b && put d
  | .ld d a => has a && put d && p == 10 && a == 14
  | .subR d a => has d && has a && flow p (p+1) d
  | .cmovb d a => has d && has a && carry p && put d
  | .test a => has a && flow p (p+1) 16 && !(live (p+1)).contains 16
  | .jz o => zero p && put 16 && plain p (p+o) 16 &&
      !(live (p+1)).contains 16 && !(live (p+o)).contains 16
  | .jmp o => plain p (p+o) 16 && !(live (p+o)).contains 16
  | .ret => true
  | _ => false

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem sites : guestProgram.zipIdx.all (fun z => valid z.2 z.1) := by decide

private theorem site {p i} (f : fetchX guestProgram p = some i) : Local p i ∧ valid p i := by
  unfold fetchX at f
  split at f <;> try contradiction
  rename_i hp
  have m : (i,p.toNat) ∈ guestProgram.zipIdx :=
    List.mem_of_getElem? (i := p.toNat) (by simp [List.getElem?_zipIdx,f])
  have a := List.all_eq_true.mp sites _ m
  simpa [Int.toNat_of_nonneg hp] using And.intro (lookup checked f) a

private theorem put {p q d x y} (h : Frame p x y) (ok : plain p q d) (v : Nat) :
    Frame q (x.set d v) (y.set d v) := by
  simp [plain,flow,List.all_eq_true] at ok
  refine ⟨?_,by simp [ok.1.2],by simp [ok.2]⟩
  intro r hr
  rcases ok.1.1 r hr with e | e
  · simp [e]
  · simp [h.reg r e]

private theorem stay {p q x y} (h : Frame p x y) (ok : plain p q 16) (no : 16 ∉ live q) :
    Frame q x y := by
  simp [plain,flow,List.all_eq_true] at ok
  refine ⟨?_,by simp [ok.1.2],by simp [ok.2]⟩
  intro r hr
  exact h.reg r ((ok.1.1 r hr).resolve_left (by intro e; subst r; contradiction))

private theorem advance {p q i x y} (h : Frame p x y) (ok : valid p i)
    (step : next i p x = some q) (v : Nat × Nat) :
    next i p y = some q ∧ Frame q (effect i x v) (effect i y v) := by
  cases i <;> simp [valid,next] at ok step <;> subst q
  case movI => exact ⟨rfl,put h ok _⟩
  case lea d a b =>
    simp only [effect,exec1,x86_add,h.reg a ok.1.1,h.reg b ok.1.2]
    exact ⟨rfl,put h ok.2 _⟩
  case leaS d a b =>
    simp only [effect,exec1,h.reg a ok.1.1,h.reg b ok.1.2]
    exact ⟨rfl,put h ok.2 _⟩
  case ld d a =>
    have f := put h ok.1.1.2 v.2
    exact ⟨rfl,f.reg,f.cf,f.zf⟩
  case movR d a =>
    simp only [effect,exec1,h.reg a ok.1]
    exact ⟨rfl,put h ok.2 _⟩
  case zero d => exact ⟨rfl,(put h ok 0).reg,fun _ => rfl,fun _ => rfl⟩
  case subR d a =>
    have hd := h.reg d ok.1.1
    have ha := h.reg a ok.1.2
    simp only [effect,exec1,hd,ha]
    refine ⟨rfl,?_,fun _ => rfl,fun _ => rfl⟩
    intro r hr
    have f := ok.2
    simp [flow,List.all_eq_true] at f
    change (x.set d (wr ((y.r d : Int) - y.r a))).r r = (y.set d _).r r
    rcases f r hr with e | e
    · simp [e]
    · simp [h.reg r e]
  case cmovb d a =>
    simp only [effect,exec1,h.cf ok.1.2,h.reg a ok.1.1.2]
    split
    · exact ⟨rfl,put h ok.2 _⟩
    · have f := put h ok.2 (y.r d)
      refine ⟨rfl,?_,f.cf,f.zf⟩
      intro r hr
      by_cases e : r = d
      · subst r; exact h.reg d ok.1.1.1
      · simpa [e] using f.reg r hr
  case test a =>
    simp only [effect,exec1,h.reg a ok.1.1]
    refine ⟨rfl,?_,fun _ => rfl,fun _ => rfl⟩
    intro r hr
    have f := ok.1.2
    simp [flow,List.all_eq_true] at f
    exact h.reg r ((f r hr).resolve_left (by intro e; subst r; exact ok.2 hr))
  case jz o =>
    simp only [next,effect,exec1,h.zf ok.1.1.1.1]
    split
    · exact ⟨trivial,stay h ok.1.1.2 ok.2⟩
    · exact ⟨trivial,stay h ok.1.1.1.2 ok.1.2⟩
  case jmp => exact ⟨rfl,stay h ok.1 ok.2⟩

/-- The handler must resume at the same PC in the same immutable instruction
list, restore live registers (including temporaries) and the consumed flag,
and re-establish the permitted user hit and private payload. No equality of
CR3, PCID, TLB contents, microarchitectural caches or other memory is required.
This is a return contract, not a model of the handler's intermediate states. -/
structure ResumeAt (t : Tenant) (n : Nat) (p : Int) (x y : XSt) : Prop extends Frame p x y where
  hit : Hit t y.m
  words : ∀ j, j < n → x.m.mem (dataPA t + 24 + 8*j) = y.m.mem (dataPA t + 24 + 8*j)

private theorem keep {x y : XSt} {t} (hit : Hit t x.m) (e : fixed y = fixed x) : Hit t y.m := by
  have h : Hit t (fixed x) := hit
  rw [← e] at h
  exact h

/-- Arbitrary simultaneous replacement outside the private data page. -/
theorem peer {t n p x} (hit : Hit t (XSt.m x)) (hn : n ≤ 256) (mem : Nat → Nat)
    (page : ∀ a, dataPA t ≤ a → a < dataPA t + 4096 → mem a = x.m.mem a) :
    ResumeAt t n p x {x with m := {x.m with mem}} := by
  refine ⟨⟨fun _ _ => rfl,fun _ => rfl,fun _ => rfl⟩,hit,?_⟩
  intro j hj
  exact (page _ (by omega) (by omega)).symm

private theorem read {d : Nat} {x : XSt} {t j} (hit : Hit t x.m) (lt : j < 256)
    (addr : x.r 14 = 8 * (cursor t + j)) :
    let a := dataPA t + 24 + 8*j
    exec1 (.ld d 14) x = effect (.ld d 14) x (a,x.m.mem a) := by
  have tr := (translate hit lt).2
  rw [← addr] at tr
  unfold XSt.r at tr
  simp only [exec1,x86,X86.step,tr]
  rfl

private theorem realize {t n p i x y} (ok : valid p i) (b : Budget t n p x)
    (hn : n ≤ 256) (hx : Hit t x.m) (h : ResumeAt t n p x y) :
    ∃ v, exec1 i x = effect i x v ∧ exec1 i y = effect i y v ∧
      fixed (exec1 i x) = fixed x ∧ fixed (exec1 i y) = fixed y := by
  cases i <;> simp [valid] at ok
  case ld d a =>
    obtain ⟨⟨_,rfl⟩,rfl⟩ := ok
    have eq := h.reg 14 (by decide)
    simp [Budget] at b
    obtain ⟨_,_,lo,bound,ne,addr⟩ := b
    let j := x.r 6 - cursor t
    have hj : j < n := by unfold j; omega
    have lt := Nat.lt_of_lt_of_le hj hn
    have a : x.r 14 = 8 * (cursor t + j) := by unfold j; omega
    have rx := read (d := d) hx lt a
    have ry := read (d := d) h.hit lt (eq.symm.trans a)
    dsimp only at rx ry
    rw [← h.words j hj] at ry
    refine ⟨_,rx,ry,?_,?_⟩
    · rw [rx]; rfl
    · rw [ry]; rfl
  case cmovb =>
    refine ⟨(0,0),rfl,rfl,?_,?_⟩ <;> simp only [exec1] <;> split <;> rfl
  all_goals exact ⟨(0,0),rfl,rfl,rfl,rfl⟩

/-- Count guest retirements only. Any finite number of returns from preemption
is permitted at each boundary, even between address formation and load. -/
inductive Trace (t : Tenant) (n : Nat) : Int → XSt → Int → XSt → Nat → Prop where
  | refl {p x} : Trace t n p x p x 0
  | pause {p x y q z k} : ResumeAt t n p x y → Trace t n p y q z k → Trace t n p x q z k
  | step {p x i r q z k} : fetchX guestProgram p = some i → next i p x = some r →
      Trace t n r (exec1 i x) q z k → Trace t n p x q z (k+1)

private structure Match (t : Tenant) (n : Nat) (p : Int) (x y : XSt) : Prop where
  budget : Budget t n p x
  hit : Hit t x.m
  same : ResumeAt t n p x y

private theorem Match.pause {t n p x y z} (m : Match t n p x y) (r : ResumeAt t n p y z) :
    Match t n p x z :=
  ⟨m.budget,m.hit,⟨fun a ha => (m.same.reg a ha).trans (r.reg a ha),
    fun h => (m.same.cf h).trans (r.cf h),fun h => (m.same.zf h).trans (r.zf h)⟩,
    r.hit,fun j hj => (m.same.words j hj).trans (r.words j hj)⟩

private theorem Match.step {t n p x y i q} (m : Match t n p x y) (hn : n ≤ 256)
    (f : fetchX guestProgram p = some i) (a : next i p x = some q) :
    next i p y = some q ∧ Match t n q (exec1 i x) (exec1 i y) := by
  obtain ⟨loc,ok⟩ := site f
  obtain ⟨v,ex,ey,fx,fy⟩ := realize ok m.budget hn m.hit m.same
  obtain ⟨b,frame⟩ := advance m.same.toFrame ok a v
  rw [← ex,← ey] at frame
  refine ⟨b,by rw [ex]; exact loc t n x v q hn m.budget a,keep m.hit fx,frame,
    keep m.same.hit fy,?_⟩
  intro j hj
  have a₁ := congrArg X86.MSt.mem fx
  have a₂ := congrArg X86.MSt.mem fy
  change (exec1 i x).m.mem = x.m.mem at a₁
  change (exec1 i y).m.mem = y.m.mem at a₂
  rw [a₁,a₂]
  exact m.same.words j hj

private theorem initial {b t q x} (e : Entry b t q x) : Match t q.code.length 0 x x := by
  refine ⟨?_,e.hit,⟨fun _ _ => rfl,fun _ => rfl,fun _ => rfl⟩,e.hit,fun _ _ => rfl⟩
  simp [Budget,e.ptr,e.len,show x.r 15 = 0 from e.zero]

private theorem shadow {t n p y q z k} (hn : n ≤ 256) (tr : Trace t n p y q z k)
    {x w l} (m : Match t n p x y) (run : XSteps guestProgram p x stop w l)
    (ret : fetchX guestProgram stop = some .ret) :
    ∃ u d, XSteps guestProgram p x q u k ∧ Match t n q u z ∧
      XSteps guestProgram q u stop w d ∧ l = k+d := by
  induction tr generalizing x l with
  | refl => exact ⟨_,_,.refl,m,run,by simp⟩
  | pause r _ ih => exact ih (m.pause r) run
  | step f a _ ih =>
    cases run with
    | refl => rw [ret] at f; cases f; cases a
    | step g c tail =>
      rw [f] at g; cases g
      obtain ⟨b,m'⟩ := m.step hn f c
      rw [a] at b; cases b
      obtain ⟨u,d,pre,s,post,len⟩ := ih m' tail
      exact ⟨u,d,.step f c pre,s,post,by omega⟩

private theorem finish {t n p x q w k} (hn : n ≤ 256) (run : XSteps guestProgram p x q w k)
    {y} (m : Match t n p x y) : ∃ z, XSteps guestProgram p y q z k ∧ Match t n q w z := by
  induction run generalizing y with
  | refl => exact ⟨_,.refl,m⟩
  | step f a _ ih =>
    obtain ⟨b,m'⟩ := m.step hn f a
    obtain ⟨z,tail,r⟩ := ih m'
    exact ⟨z,.step f b tail,r⟩

private theorem answers {x y} (h : Frame stop x y) : reply y = reply x := by
  have a := h.reg 8 (by change 8 ∈ live 68; decide)
  have b := h.reg 9 (by change 9 ∈ live 68; decide)
  simp only [reply,a,b]

/-- Erase any finite interrupted prefix. The reference run has exactly the
same retired prefix length and PC. Even if preemption stops here the actual
machine can complete with exactly the remaining reference budget. -/
theorem simulation {b t q x p y k} (h : Input b t q) (e : Entry b t q x)
    (tr : Trace t q.code.length 0 x p y k) :
    ∃ u w z d, XSteps guestProgram 0 x p u k ∧ ResumeAt t q.code.length p u y ∧
      XSteps guestProgram p u stop w d ∧ Post b t q x w (k+d) ∧
      XSteps guestProgram p y stop z d ∧ ResumeAt t q.code.length stop w z ∧
      reply z = (engine q.input q.code).elim .invalid Response.result := by
  obtain ⟨w,l,run,post⟩ := execute h e
  obtain ⟨u,d,pre,m,tail,rfl⟩ := shadow h.len tr (initial e) run post.atRet
  obtain ⟨z,last,m'⟩ := finish h.len tail m
  exact ⟨u,w,z,d,pre,m.same,tail,post,last,m'.same,(answers m'.same.toFrame).trans post.answer⟩

/-- Exact uninterrupted count, answer and image prediction. `Low.Post` belongs
only to the reference: peer writes need not be rolled back at return. -/
theorem every_return {b t q x y k} (h : Input b t q) (e : Entry b t q x)
    (tr : Trace t q.code.length 0 x stop y k) :
    (∃ u, XSteps guestProgram 0 x stop u k ∧ Post b t q x u k ∧
      ResumeAt t q.code.length stop u y) ∧
    reply y = (engine q.input q.code).elim .invalid Response.result ∧
    predict b t = some (reply y) ∧ k ≤ 95 * q.code.length + 60 := by
  obtain ⟨u,_,_,_,pre,same,_⟩ := simulation h e tr
  have post := Low.every_return h e pre
  rw [answers same.toFrame]
  exact ⟨⟨u,pre,post,same⟩,post.answer,post.predicted,post.bound⟩

/-! Local negative witnesses. These use a concrete machine prefix, not an
assumption that the example memory is a whole accepted paired ELF. -/
namespace Witness

def seed : XSt :=
  let x := input ByteArray.empty .a (fun _ => 0)
  {x with m := {x.m with
    reg := fun r => if r = 6 then cursor .a else if r = 1 ∨ r = 2 then 2 else 0
    mem := fun p => if p = dataPA .a + 24 then 1 else 2}}

def branch := execL (guestProgram.take 6) seed
def load := execL (guestProgram.take 10) seed

set_option maxRecDepth 4096 in
theorem reachable : XSteps guestProgram 0 seed 6 branch 6 ∧
    XSteps guestProgram 6 branch 10 load 4 := by
  constructor
  · exact run_seq guestProgram (guestProgram.drop 6) (guestProgram.take 6) [] seed
      (by simp) (List.all_eq_true.mp (by decide))
  · exact .step (i := .jz 62) (pc' := 7) rfl rfl
      (.step (i := .test 1) (pc' := 8) rfl rfl
      (.step (i := .jz 56) (pc' := 9) rfl rfl
      (.step (i := .leaS 14 15 6) (pc' := 10) rfl rfl .refl)))

/-- Clobbering only ZF after TEST skips the entire nonempty job. -/
theorem lost_zero : fetchX guestProgram 6 = some (.jz 62) ∧
    next (.jz 62) 6 branch = some 7 ∧ next (.jz 62) 6 {branch with zf := true} = some stop :=
  ⟨rfl,rfl,rfl⟩

def selectCount := execL [.ld 11 14,.lea 6 6 0,.movR 14 2,.zero 13,.subR 14 0] load

set_option maxRecDepth 4096 in
/-- CF is live after SUB even though the correct decrement cannot borrow. -/
theorem lost_carry : XSteps guestProgram 10 load 15 selectCount 5 ∧
    fetchX guestProgram 15 = some (.cmovb 14 13) ∧
    (exec1 (.cmovb 14 13) selectCount).r 14 = 1 ∧
    (exec1 (.cmovb 14 13) {selectCount with cf := true}).r 14 = 0 := by
  refine ⟨?_,rfl,?_⟩
  · exact run_seq guestProgram (guestProgram.drop 15)
      [.ld 11 14,.lea 6 6 0,.movR 14 2,.zero 13,.subR 14 0] (guestProgram.take 10)
      load rfl (List.all_eq_true.mp (by decide))
  · decide +kernel

def changedWord : XSt :=
  {load with m := {load.m with mem := X86.upd load.m.mem (dataPA .a + 24) 2}}

def changedMap : XSt :=
  {load with m := {load.m with tlb := fun _ _ => some (2^63 + dataPA .b + 6)}}

set_option maxRecDepth 8192 in
/-- At the emitted load: replacing one private word with the hit intact,
redirecting the cached page with all memory intact, or clobbering only R14
in the middle of the lowered read each changes the live result. -/
theorem lost_read : fetchX guestProgram 10 = some (.ld 11 14) ∧
    Hit .a load.m ∧ Hit .a changedWord.m ∧ changedMap.m.mem = load.m.mem ∧
    (exec1 (.ld 11 14) load).r 11 = 1 ∧
    (exec1 (.ld 11 14) changedWord).r 11 = 2 ∧
    (exec1 (.ld 11 14) changedMap).r 11 = 2 ∧
    (exec1 (.ld 11 14) (load.set 14 (load.r 14 + 8))).r 11 = 2 := by
  have h := cached ByteArray.empty .a (fun _ => 0)
  refine ⟨rfl,h,h,rfl,?_⟩
  decide +kernel

end Witness
end FormLang.Backend.X64.Guest.Resume
