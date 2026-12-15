import FormLang.Backend.X64Guest
import FormLang.Backend.X64StackLow
import FormLang.Backend.X64ResetBytes
import FormLang.Backend.X64Placement
import FormLang.Architecture.PairedImage

/-! Sequential CPL0 `end_service` reset through the last POP. The active
supervisor large page has warm dirty translations for the three pages used.
Instruction fetch and the caller's control flow are not part of XSteps. -/
namespace FormLang.Backend.X64.Scrub.Low
open Isa Sys KBootPages Architecture Dispatch.Low
set_option maxRecDepth 4096
set_option maxHeartbeats 250000

private def iter : List XInstr := [.leaS 14 15 3, .st 14 10, .lea 3 3 0,
  .movR 14 11, .zero 13, .subR 14 0, .cmovb 14 13, .movR 11 14]

private structure Ready (x : XSt) (p n : Nat) : Prop where
  gp : x.r 15 = 0
  one : x.r 0 = 1
  zero : x.r 10 = 0
  ptr : x.r 3 = p
  left : x.r 11 = n

private theorem tick {x p n} (r : Ready x p (n+1)) (hn : n < W)
    (h : Hit x.m (8*p) true) :
    let y := execL iter x
    Ready y (p+1) n ∧ Stable x y ∧ y.r RSP = x.r RSP ∧
      y.m.mem = X86.upd x.m.mem (8*p) 0 ∧
      ∀ q, q ∉ [3,11,13,14] → y.r q = x.r q := by
  simp only [iter, execL, List.foldl_cons, List.foldl_nil, show exec1 (.leaS 14 15 3) x = x.set 14 (8*p) by
    simp [exec1,r.gp,r.ptr], store x 10 _ h]
  obtain ⟨gp,one,zero,ptr,left⟩ := r
  unfold XSt.r at gp one zero ptr left
  simp [exec1,x86_add,put,touch,XSt.set,XSt.r,X86.upd,one,zero,ptr,left,
    wr_nat hn,RSP]
  refine ⟨⟨gp,one,zero,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,?_⟩
  intro q h3 h11 h13 h14
  simp [h3,h11,h13,h14]

private theorem loop {x p n} (r : Ready x p n) (hn : n < W)
    (hits : ∀ i, i < n → Hit x.m (8*(p+i)) true) :
    ∃ y, XSteps reset 11 x 22 y (11*n+2) ∧ Stable x y ∧ y.r RSP = x.r RSP ∧
      (∀ i, i < n → y.m.mem (8*(p+i)) = 0) ∧
      (∀ a, (∀ i, i < n → a ≠ 8*(p+i)) → y.m.mem a = x.m.mem a) ∧
      Ready y (p+n) 0 ∧ ∀ q, q ∉ [3,11,13,14] → y.r q = x.r q := by
  induction n generalizing x p with
  | zero =>
    refine ⟨exec1 (.test 11) x, .step (i := .test 11) rfl (pc' := 12) rfl
      (.step (i := .jz 10) rfl (pc' := 22) ?_ .refl), ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,
      rfl, by simp, fun _ _ => rfl, ⟨r.gp,r.one,r.zero,r.ptr,r.left⟩, fun _ _ => rfl⟩
    simp [next,exec1,r.left]
  | succ n ih =>
    let t := exec1 (.test 11) x
    have a : XSteps reset 11 x 13 t 2 := by
      refine .step (i := .test 11) rfl (pc' := 12) rfl
        (.step (i := .jz 10) rfl (pc' := 13) ?_ .refl)
      simp [next,exec1,r.left]
    have b : XSteps reset 13 t 21 (execL iter t) 8 :=
      run_seq reset (reset.drop 21) iter (reset.take 13) t rfl (by decide)
    have c : XSteps reset 21 (execL iter t) 11 (execL iter t) 1 :=
      .one (i := .jmp (-10)) rfl rfl
    obtain ⟨rr,s,sp,m,keep⟩ := tick (x := t) (p := p) (n := n)
      ⟨r.gp,r.one,r.zero,r.ptr,r.left⟩ (by omega) (hits 0 (by omega))
    obtain ⟨y,d,st,sy,z,f,done,k⟩ := ih rr (by omega) (by
      intro i hi
      rw [Nat.add_assoc]; exact s.hit (hits _ (by omega)))
    refine ⟨y, ?_, Stable.trans (t := x) ⟨s.tlb,s.cr3,s.cpl,s.smap,s.ac,s.pkru⟩ st,
      sy.trans sp, ?_, ?_, by rwa [show p+(n+1) = p+1+n by omega],
      fun q hq => (k q hq).trans (keep q hq)⟩
    · rw [show 11*(n+1)+2 = 2+8+1+(11*n+2) by omega]
      exact ((a.trans b).trans c).trans d
    · intro i hi
      cases i with
      | zero => rw [f _ (by intros; omega),m]; simp [X86.upd]
      | succ i => rw [show p+i.succ = p+1+i by omega]; exact z _ (by omega)
    · intro q hq
      rw [f q (by intro i hi; rw [Nat.add_assoc]; exact hq _ (by omega)), m,
        X86.upd, ite_eq_right (show q ≠ 8*p from hq 0 (by omega))]; rfl

/-- RDI after shifting the physical data pointer by three. -/
def first (j : Tenant) := (root j + 4)*512
/-- TOP minus interrupt frame, CALL, alignment pad and CALL. -/
def stack (j : Tenant) := (root j + 6)*4096 + 16384 - 176 - 24

def outside (j : Tenant) (a : Nat) := a < stack j - 48 ∨ stack j ≤ a

structure RangeCall (top p n : Nat) (x : XSt) : Prop where
  arg : x.r 7 = p
  count : x.r 6 = n
  sp : x.r RSP = top
  data : ∀ i, i < n → Hit x.m (8*(p+i)) true
  slots : ∀ a, top - 48 ≤ a → a < top → ∀ w, Hit x.m a w

structure RangeResult (top p n : Nat) (x y : XSt) : Prop where
  stable : Stable x y
  savedRegs : ∀ q ∈ saved, y.r q = x.r q
  sp : y.r RSP = top
  df : y.df = x.df
  clear : ∀ i, i < n → y.m.mem (8*(p+i)) = 0
  frame : ∀ a, (a < top - 48 ∨ top ≤ a) → (∀ i, i < n → a ≠ 8*(p+i)) → y.m.mem a = x.m.mem a
  words : (∀ r q, homeO r = some q → x.r q < W) → ∀ r q, homeO r = some q → y.r q < W

structure StackCall (top : Nat) (j : Tenant) (x : XSt) : Prop where
  arg : x.r 7 = first j
  count : x.r 6 = 1024
  sp : x.r RSP = top
  data : ∀ i, i < 1024 → Hit x.m (8*(first j+i)) true
  slots : ∀ a, top - 48 ≤ a → a < top → ∀ w, Hit x.m a w

structure StackResult (top : Nat) (j : Tenant) (x y : XSt) : Prop where
  stable : Stable x y
  savedRegs : ∀ q ∈ saved, y.r q = x.r q
  sp : y.r RSP = top
  df : y.df = x.df
  clear : ∀ i, i < 1024 → y.m.mem (8*(first j+i)) = 0
  frame : ∀ a, (a < top - 48 ∨ top ≤ a) → (∀ i, i < 1024 → a ≠ 8*(first j+i)) → y.m.mem a = x.m.mem a

structure Call (j : Tenant) (x : XSt) : Prop where
  arg : x.r 7 = first j
  count : x.r 6 = 1024
  sp : x.r RSP = stack j
  data : ∀ i, i < 1024 → Hit x.m (8*(first j+i)) true
  slots : ∀ a, stack j - 48 ≤ a → a < stack j → ∀ w, Hit x.m a w

structure Result (j : Tenant) (x y : XSt) : Prop where
  stable : Stable x y
  savedRegs : ∀ q ∈ saved, y.r q = x.r q
  sp : y.r RSP = stack j
  df : y.df = x.df
  clear : ∀ i, i < 1024 → y.m.mem (8*(first j+i)) = 0
  frame : ∀ a, outside j a → (∀ i, i < 1024 → a ≠ 8*(first j+i)) → y.m.mem a = x.m.mem a

private def initRegs : List XInstr := [.movI 15 0,.movI 0 1,.movI 10 0,.lea 11 6 10,.lea 3 7 10]

private theorem setup (u : XSt) : Ready (execL initRegs u) (u.r 7) (u.r 6) ∧
    Stable u (execL initRegs u) ∧ (execL initRegs u).r RSP = u.r RSP ∧
    (execL initRegs u).m.mem = u.m.mem := by
  exact ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩

private theorem range_words {top p n x} (h : RangeCall top p n x) (big : 48 ≤ top)
    (endFit : p+n < W) (away : 8*(p+n) ≤ top-48 ∨ top ≤ 8*p) :
    ∃ y, XSteps reset 0 x 28 y (11*n+19) ∧ fetchX reset 28 = some .ret ∧ RangeResult top p n x y ∧
      ∀ q, q ≠ RSP → (q ≠ 10 → q ≠ 11 → x.r q < W) → y.r q < W := by
  let u := execL (saved.map .push) x
  obtain ⟨regs,slots,other,st⟩ := Dispatch.Low.pushes saved x (by decide)
    (by rw [h.sp]; exact big) (by
      intro k hk; change k < 6 at hk; rw [h.sp]; exact h.slots _ (by omega) (by omega) _)
  change ∀ q, u.r q = if q = RSP then x.r RSP - 48 else x.r q at regs
  let t := execL initRegs u
  have run : XSteps reset 0 x 11 t 11 := by
    have a : XSteps reset 0 x 6 u 6 :=
      run_seq reset (reset.drop 6) (saved.map .push) [] x rfl (by decide)
    have b : XSteps reset 6 u 11 t 5 :=
      run_seq reset (reset.drop 11) initRegs (reset.take 6) u rfl (by decide)
    exact a.trans b
  obtain ⟨r,st',sp',mem⟩ := setup u
  rw [regs 7,regs 6,ite_eq_right (show 7 ≠ RSP by decide),
    ite_eq_right (show 6 ≠ RSP by decide),h.arg,h.count] at r
  have ts : Stable x t := st.trans st'
  obtain ⟨v,b,s,sp,z,f,done,keep⟩ := loop r (by omega) (fun i hi => ts.hit (h.data i hi))
  have vs := ts.trans s
  have vsP : v.r RSP = top - 48 := by rw [sp,sp',regs,ite_eq_left rfl,h.sp]
  have slot : ∀ k (hk : k < 6), v.m.mem (top - 8*(k+1)) = x.r saved[k] := by
    intro k hk
    rw [f _ (by intro i hi; omega),mem]
    have e := slots k hk
    rw [h.sp] at e; exact e
  let y := execL epi v
  have ep : XSteps reset 22 v 28 y 6 :=
    run_seq reset [.ret] epi (pro 0 ++ body) v rfl (by decide)
  obtain ⟨ps,pr,pkeep,pm,pt⟩ := Dispatch.Low.pops [15,14,13,12,5,3] v (by decide) (by decide)
    (by intro k hk; change k < 6 at hk; rw [vsP]; exact vs.hit (h.slots _ (by omega) (by omega) _))
  have full : XSteps reset 0 x 28 y (11*n+19) := by
    rw [show 11*n+19 = 11+(11*n+2)+6 by omega]
    exact (run.trans b).trans ep
  change y.m.mem = v.m.mem at pm
  have restore : ∀ q ∈ saved, y.r q = x.r q := by
    intro q hq
    have rev : ∀ k (hk : k < 6), y.r saved[k] = x.r saved[k] := by
      intro k hk
      have e := pr (5-k) (by simp; omega)
      rw [vsP,show top - 48 + 8*(5-k) = top - 8*(k+1) by omega,slot k hk] at e
      have ix : [15,14,13,12,5,3][5-k]'(by simp; omega) = saved[k] := by
        have : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 := by omega
        rcases this with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
      rw [ix] at e; exact e
    obtain ⟨k,hk,rfl⟩ := List.mem_iff_getElem.mp hq
    exact rev k hk
  have word : ∀ q, q ≠ RSP → (q ≠ 10 → q ≠ 11 → x.r q < W) → y.r q < W := by
    intro q ns bound
    by_cases hs : q ∈ saved
    · rw [restore q hs]; simp [saved] at hs; exact bound (by omega) (by omega)
    simp [saved] at hs
    have e : y.r q = v.r q := pkeep q ns (by simp; omega)
    rw [e]
    by_cases h0 : q = 0
    · rw [h0,done.one]; decide
    by_cases h10 : q = 10
    · rw [h10,done.zero]; decide
    by_cases h11 : q = 11
    · rw [h11,done.left]; decide
    rw [keep q (by simp; omega)]
    have eq : t.r q = u.r q := by
      simp [t,initRegs,execL,exec1,x86_mov,x86_add,XSt.set,XSt.r,X86.upd,h0,h10,h11,hs.1,hs.2.2.2.2.2]
    rw [eq,regs,ite_eq_right ns]; exact bound h10 h11

  refine ⟨y,full,rfl,⟨vs.trans pt,restore,?_,full.df,?_,?_,?_⟩,word⟩
  · change y.r RSP = v.r RSP + 48 at ps; rw [ps,vsP]; omega
  · rw [pm]; exact z
  · intro a ho ha
    rw [pm,f _ ha,mem]; apply other
    rw [h.sp]; exact ho
  · intro bounds a q ha
    have ns : q ≠ RSP := by
      unfold homeO at ha
      split at ha <;> cases ha <;> decide
    exact word q ns (fun _ _ => bounds a q ha)

/-- No path or successful-step hypothesis. All pushes, stores and pops go
through X86.step with low addresses. RET is terminal in the backend. -/
theorem range_at {top p n x} (h : RangeCall top p n x) (big : 48 ≤ top)
    (endFit : p+n < W) (away : 8*(p+n) ≤ top-48 ∨ top ≤ 8*p) :
    ∃ y, XSteps reset 0 x 28 y (11*n+19) ∧ fetchX reset 28 = some .ret ∧ RangeResult top p n x y := by
  obtain ⟨y,run,ret,r,_⟩ := range_words h big endFit away
  exact ⟨y,run,ret,r⟩

/-- Reset clears the two loop registers, so only the other four need input bounds. -/
theorem survivor {j x y} (h : Call j x) (path : XSteps reset 0 x 28 y 11283)
    (small : ∀ r ∈ [5,8,9,12], x.r r < 2^64) : ∀ r ∈ [5,8,9,10,11,12], y.r r < 2^64 := by
  have c : RangeCall (stack j) (first j) 1024 x := ⟨h.arg,h.count,h.sp,h.data,h.slots⟩
  obtain ⟨z,run,ret,_,word⟩ := range_words c (by cases j <;> decide) (by cases j <;> decide)
    (.inl (by cases j <;> decide))
  have eq := (ret_det ret path run).1
  rw [eq]
  intro q hq
  simp at hq
  apply word q (by unfold RSP; omega)
  intro h10 h11
  exact small q (by simp; omega)

theorem wrapped_at {top j x} (h : StackCall top j x) (big : 48 ≤ top)
    (away : 8*(first j+1024) ≤ top-48) :
    ∃ y, XSteps reset 0 x 28 y 11283 ∧ fetchX reset 28 = some .ret ∧ StackResult top j x y := by
  have c : RangeCall top (first j) 1024 x := ⟨h.arg,h.count,h.sp,h.data,h.slots⟩
  obtain ⟨y,run,ret,r⟩ := range_at c big (by cases j <;> decide) (.inl away)
  exact ⟨y,run,ret,r.stable,r.savedRegs,r.sp,r.df,r.clear,r.frame⟩

theorem wrapped {j x} (h : Call j x) :
    ∃ y, XSteps reset 0 x 28 y 11283 ∧ fetchX reset 28 = some .ret ∧ Result j x y := by
    have c : StackCall (stack j) j x := ⟨h.arg,h.count,h.sp,h.data,h.slots⟩
    obtain ⟨y,run,ret,r⟩ := wrapped_at c (by cases j <;> decide) (by cases j <;> decide)
    exact ⟨y,run,ret,r.stable,r.savedRegs,r.sp,r.df,r.clear,r.frame⟩

/-- The backend's little-endian byte at a physical address, including
unaligned offsets, not a separate memory lookup at an unaligned key. -/
def byte (x : XSt) (a : Nat) := getB (x.m.mem (cell a)) (a%8) 1

theorem bytes {j x y} (r : Result j x y) :
    (∀ a, privateByte j a → byte y a = 0) ∧
    ∀ a, privateByte (peer j) a → byte y a = byte x a := by
  constructor
  · intro a h
    have b : 8*first j ≤ a ∧ a < 8*(first j+1024) := by
      unfold privateByte at h; unfold first; omega
    have e := r.clear (a/8-first j) (by omega)
    rw [show 8*(first j+(a/8-first j)) = cell a by unfold cell; omega] at e
    simp [byte,e,getB]
  · intro a h
    unfold byte
    rw [r.frame (cell a)]
    · cases j <;> simp [privateByte,peer,root,outside,stack,cell] at * <;> omega
    · intro i hi; cases j <;> simp [privateByte,peer,root,first,cell] at * <;> omega

/-- Source evidence via X64Scrub.safe_run, not the high-map wrapper. The
logical environment translates word indices to physical cells. -/
def logical (j : Tenant) (x : XSt) : Env :=
  ⟨X86.KBASE,stack j,fun a => ¬outside j a,x.m.mem⟩

theorem source {j x y} (h : Call j x) (r : Result j x y) :
    ∃ u, SRun code (logical j x) 0 (view x) code.length u (KScrub.scrubCost 1024) 11270 ∧
      KScrub.Cleared (view x) u 1024 ∧ KScrub.Preserved (view x) u ∧
      ∀ k, outside j (8*k) → y.m.mem (8*k) = u.mem k := by
  have a : (view x).regs 0 = first j := h.arg
  have b : (view x).regs 1 = 1024 := h.count
  have ar : Arena (logical j x) ((view x).regs 0) ((view x).regs 1) := by
    rw [a,b]; constructor
    · cases j <;> decide
    · intro i hi; cases j <;> simp [Win,logical,first,root,outside,stack,X86.KBASE] <;> omega
  obtain ⟨u,s,c,p⟩ := safe_run (view x) ar
  rw [b] at s c
  refine ⟨u,s,c,p,?_⟩
  intro k hk
  rw [c k,a]; split
  · have e := r.clear (k-first j) (by omega)
    rwa [show first j+(k-first j) = k by omega] at e
  · exact r.frame _ hk (by intros; omega)

/-- Only the path shared by the low supervisor addresses. Hardware has set
A along the path and D at the 2 MiB leaf. Other entries are unrestricted. -/
def Tables (j : Tenant) (x : XSt) : Prop :=
  x.m.cr3 = root j * 4096 ∧
  x.m.mem (root j * 4096) = (root j+1)*4096+39 ∧
  x.m.mem ((root j+1)*4096) = (root j+2)*4096+39 ∧
  x.m.mem ((root j+2)*4096) = 227

def leaf (j : Tenant) (a : Nat) : X86.Leaf :=
  ⟨a/4096*4096,true,false,false,(root j+2)*4096,false,0⟩

/-- Even a fresh architectural walk sees the same supervisor leaf. -/
theorem walk {j x} (t : Tables j x) {a : Nat} (ha : a < 2^21) :
    (X86.walk x.m.mem x.m.cr3 a).1 = some (leaf j a) := by
  have ix : ∀ l, 1 ≤ l → l ≤ 3 → X86.idx a l = 0 := by
    intro l hl hu
    have : l=1 ∨ l=2 ∨ l=3 := by omega
    rcases this with rfl|rfl|rfl <;> simp [X86.idx] <;> omega
  obtain ⟨cr,e,f,g⟩ := t
  rw [cr]
  cases j <;> simp [X86.walk,X86.walkL,ix 1 (by decide) (by decide),
    ix 2 (by decide) (by decide),ix 3 (by decide) (by decide),X86.upd,root,
    X86.present,X86.nextBase,X86.psBit,X86.wBit,X86.uBit,X86.xdBit,X86.gBit,
    X86.pkOf,leaf,Nat.mod_eq_of_lt ha] at e f g ⊢ <;> simp [e,f,g]

def used (j : Tenant) (a : Nat) := privateByte j a ∨ (stack j - 48 ≤ a ∧ a < stack j)

structure Active (j : Tenant) (x : XSt) : Prop where
  tables : Tables j x
  supervisor : x.m.cpl = 0
  warm : ∀ a, used j a → X86.look x.m.tlb (X86.pcid x.m) (X86.vpn a) =
    some (X86.enc (leaf j a) true)

theorem Active.hit {j x} (h : Active j x) {a} (ha : used j a) (w : Bool) : Hit x.m a w := by
  have lo : a < 2^21 := by cases j <;> simp [used,privateByte,root,stack] at ha <;> omega
  refine ⟨by unfold X86.KBASE; omega,_,h.warm a ha,?_⟩
  have lim : a/4096*4096 ≤ a := Nat.div_mul_le_self _ _
  have small : a/4096*4096 < 4503599627370496 := Nat.lt_of_le_of_lt lim (Nat.lt_trans lo (by decide))
  have small' : a/4096*4096 + 66 < 4503599627370496 := by
    exact Nat.lt_trans (Nat.add_lt_add_right (Nat.lt_of_le_of_lt lim lo) 66) (by decide)
  simp [X86.enc,leaf,Nat.mod_eq_of_lt small,X86.allowed,h.supervisor,X86.dBit,
    X86.wBit,X86.uBit,X86.fr,X86.nextBase,Nat.mod_eq_of_lt small']
  all_goals cases w <;> simp <;> omega

theorem Active.call {j x} (h : Active j x) (arg : x.r 7 = first j)
    (count : x.r 6 = 1024) (sp : x.r RSP = stack j) : Call j x := by
  refine ⟨arg,count,sp,?_,fun _ l u => h.hit (.inr ⟨l,u⟩)⟩
  intro i hi
  apply h.hit
  left; unfold privateByte first; omega

/-- Both tenants' entire four-frame paging regions survive, even entries
not consulted by this call. -/
theorem tables_preserved {j x y} (r : Result j x y) (k : Tenant) (a : Nat)
    (lo : root k*4096 ≤ a) (hi : a < (root k+4)*4096) : y.m.mem a = x.m.mem a := by
  apply r.frame
  · cases j <;> cases k <;> simp [root,outside,stack] at * <;> omega
  · intro i h; cases j <;> cases k <;> simp [root,first] at * <;> omega

theorem Active.after {j x y} (h : Active j x) (r : Result j x y) : Active j y := by
  obtain ⟨cr,e,f,g⟩ := h.tables
  have st := r.stable
  refine ⟨⟨st.cr3.trans cr,?_,?_,?_⟩,st.cpl.trans h.supervisor,?_⟩
  · rw [tables_preserved r j _ (by omega) (by omega),e]
  · rw [tables_preserved r j _ (by omega) (by omega),f]
  · rw [tables_preserved r j _ (by omega) (by omega),g]
  · intro a ha; rw [st.tlb,X86.pcid,st.cr3]; exact h.warm a ha

/-- Connect live path words to the checked ELF without requiring the rest
of RAM (notably either job's data and stack) to equal its initial image. -/
def loaded (b : ByteArray) (j : Tenant) (x : XSt) :=
  x.m.cr3 = jobCR3 b j ∧
  x.m.mem (root j*4096) = X86.setA (entry b (root j) 0) ∧
  x.m.mem ((root j+1)*4096) = X86.setA (entry b (root j+1) 0) ∧
  x.m.mem ((root j+2)*4096) = X86.setD (X86.setA (entry b (root j+2) 0))

theorem linked {b : ByteArray} (ok : PairedImage.accept b) (j : Tenant) (x : XSt) :
    b.extract 0x1cb0 (0x1cb0+100) = ⟨resetBytes.toArray⟩ ∧ (loaded b j x ↔ Tables j x) := by
  obtain ⟨_,eq,_,text⟩ := PairedImage.linked ok 0x1cb0 (encodeAll reset)
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  rw [reset_encodeAll] at eq
  cases eq
  refine ⟨by simpa only [ByteArray.size,List.size_toArray,reset_decoded.1] using text,?_⟩
  simp only [PairedImage.accept,KBootPages.accept,Bool.and_eq_true,List.all_eq_true,beq_iff_eq] at ok
  have check := ok.1.1.1
  have a := KBootPages.checked check j 0 (by decide) 0 (by decide)
  rw [Nat.add_zero] at a
  unfold loaded
  rw [ok.1.1.2 j (by cases j <;> simp),a,
    KBootPages.checked check j 1 (by decide) 0 (by decide),
    KBootPages.checked check j 2 (by decide) 0 (by decide)]
  cases j <;> rfl

/-- One retired job, arbitrary initial contents. The translation input is
just the active path and cached leaves, never a trace or postcondition. -/
theorem execute {j x} (h : Active j x) (arg : x.r 7 = first j)
    (count : x.r 6 = 1024) (sp : x.r RSP = stack j) :
    ∃ y, XSteps reset 0 x 28 y 11283 ∧ fetchX reset 28 = some .ret ∧ Result j x y ∧
    Active j y ∧ y.m.mem (stack j) = x.m.mem (stack j) ∧
    (∀ a, privateByte j a → byte y a = 0) ∧
    (∀ a, privateByte (peer j) a → byte y a = byte x a) ∧
    ∃ u, SRun code (logical j x) 0 (view x) code.length u (KScrub.scrubCost 1024) 11270 ∧
      KScrub.Cleared (view x) u 1024 ∧ KScrub.Preserved (view x) u ∧
      ∀ k, outside j (8*k) → y.m.mem (8*k) = u.mem k := by
  have c := h.call arg count sp
  obtain ⟨y,run,ret,r⟩ := wrapped c
  exact ⟨y,run,ret,r,h.after r,r.frame _ (.inr (Nat.le_refl _))
    (by intro i hi; cases j <;> simp [stack,root,first] <;> omega),
    (bytes r).1,(bytes r).2,source c r⟩

/-- ELF-facing corollary. The caller supplies the shifted TCB data field,
not an independently chosen private range. -/
theorem paired {b j x} (ok : PairedImage.accept b) (layout : Placement.layout b j)
    (path : loaded b j x) (cpl : x.m.cpl = 0)
    (warm : ∀ a, used j a → X86.look x.m.tlb (X86.pcid x.m) (X86.vpn a) =
      some (X86.enc (leaf j a) true))
    (arg : x.r 7 = entry b (root j+6) 3 / 8) (count : x.r 6 = 1024)
    (sp : x.r RSP = stack j) :
    b.extract 0x1cb0 (0x1cb0+100) = ⟨resetBytes.toArray⟩ ∧
    (∀ a, used j a → (X86.walk x.m.mem x.m.cr3 a).1 = some (leaf j a)) ∧
    ∃ y, XSteps reset 0 x 28 y 11283 ∧ Result j x y ∧ loaded b j y ∧
      (∀ a, privateByte j a → byte y a = 0) ∧
      ∀ a, privateByte (peer j) a → byte y a = byte x a := by
  obtain ⟨text,eq⟩ := linked ok j x
  have h : Active j x := ⟨eq.mp path,cpl,warm⟩
  have base : x.r 7 = first j := by
    rw [arg,(Placement.saved layout).1]; cases j <;> rfl
  obtain ⟨y,run,_,r,post,_,z,f,_⟩ := execute h base count sp
  refine ⟨text,?_,y,run,r,(linked ok j y).2.mpr post.tables,z,f⟩
  intro a ha
  apply walk h.tables
  cases j <;> simp [used,privateByte,root,stack] at ha <;> omega

end FormLang.Backend.X64.Scrub.Low
