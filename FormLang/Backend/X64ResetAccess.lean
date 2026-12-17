import FormLang.Backend.X64RetirePair

/-! Data attempts at arbitrary instruction boundaries of the linked low reset.
Includes the six pushes and six pops. RET is terminal in XSteps. This is not
instruction fetch, caller execution, interrupt, or speculative isolation. -/
namespace FormLang.Backend.X64.Scrub.Low.Access
open Isa Sys KBootPages Architecture Dispatch.Low

private structure Shape where
  top : Nat
  base : Nat
  count : Nat
  region : Nat → Prop
  big : 48 ≤ top
  align : top % 8 = 0
  small : count ≤ 1024
  slots : ∀ a, top - 48 ≤ a → a < top → region a
  words : ∀ k, k < count → ∀ d, d < 8 → region (8*(base+k)+d)

private def tenant (j : Tenant) : Shape where
  top := stack j
  base := first j
  count := 1024
  region := used j
  big := by cases j <;> decide
  align := by cases j <;> decide
  small := by decide
  slots := fun _ lo hi => Or.inr ⟨lo,hi⟩
  words := by intros; left; unfold privateByte first; omega

-- On PCs 16 through 20 the pointer has advanced but the count has not.
private def Inv (j : Shape) (p : Int) (x : XSt) : Prop :=
  x.r RSP = (if p < 6 then j.top - 8*p.toNat else j.top - 48 + 8*(p-22).toNat) ∧
  (p ≤ 10 → x.r 7 = j.base ∧ x.r 6 = j.count) ∧
  (7 ≤ p ∧ p ≤ 21 → x.r 15 = 0) ∧
  (8 ≤ p ∧ p ≤ 21 → x.r 0 = 1) ∧
  (9 ≤ p ∧ p ≤ 21 → x.r 10 = 0) ∧
  (p = 10 → x.r 11 = j.count) ∧
  (11 ≤ p ∧ p ≤ 21 → j.base ≤ x.r 3 ∧
    x.r 3 + x.r 11 = j.base + j.count + (if 16 ≤ p ∧ p ≤ 20 then 1 else 0)) ∧
  (p = 12 → x.zf = decide (x.r 11 = 0)) ∧
  (13 ≤ p ∧ p ≤ 20 → x.r 11 ≠ 0) ∧
  (p = 14 → x.r 14 = 8*x.r 3) ∧
  (17 ≤ p ∧ p ≤ 18 → x.r 14 = x.r 11) ∧
  (p = 19 → x.cf = false) ∧ (19 ≤ p ∧ p ≤ 20 → x.r 14 + 1 = x.r 11)

-- Register-only projection, allowing arbitrary popped data.
private def effect (i : XInstr) (x : XSt) (v : Nat) : XSt :=
  match i with
  | .push _ => x.set RSP (x.r RSP - 8)
  | .pop r => (x.set r v).set RSP (x.r RSP + 8)
  | .st .. => x
  | _ => exec1 i x

private def Local (p : Int) (i : XInstr) : Prop :=
  ∀ j x v q, Inv j p x → next i p x = some q → Inv j q (effect i x v)

private def Check : Nat → List XInstr → Prop
  | _, [] => True
  | k, i :: l => Local k i ∧ Check (k+1) l

private theorem dec {a : Nat} (ha : a ≠ 0) (hb : a ≤ 1025) : wr ((a : Int) - 1) + 1 = a := by
  unfold wr
  rw [Int.emod_eq_of_lt (by omega) (by omega)]
  omega

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem checked : Check 0 reset := by
  change Check 0 [.push 3,.push 5,.push 12,.push 13,.push 14,.push 15,
    .movI 15 0,.movI 0 1,.movI 10 0,.lea 11 6 10,.lea 3 7 10,
    .test 11,.jz 10,.leaS 14 15 3,.st 14 10,.lea 3 3 0,.movR 14 11,
    .zero 13,.subR 14 0,.cmovb 14 13,.movR 11 14,.jmp (-10),
    .pop 15,.pop 14,.pop 13,.pop 12,.pop 5,.pop 3,.ret]
  repeat' first | exact True.intro | apply And.intro
  all_goals
    intro j x v q h hp
    simp [next] at hp
    try split at hp
    all_goals subst q
    all_goals simp [Inv,effect,exec1,x86_mov,x86_add,XSt.set,XSt.r,X86.upd,RSP] at h ⊢
    all_goals first | exact h | omega | skip
  · obtain ⟨a,b,c,d,e⟩ := h
    exact ⟨a,b,c,d,e,rfl⟩
  · rename_i hz
    obtain ⟨a,b,c,d,e,f⟩ := h
    exact ⟨a,b,c,d,e,fun eq => hz (f.trans (decide_eq_true eq))⟩
  · obtain ⟨a,b,c,d,e,f,g⟩ := h
    refine ⟨a,b,c,d,e,f,decide_eq_false (by omega),?_⟩
    have := j.small
    rw [c,g]; exact dec f (by omega)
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

/-- Exhaustive whitelist. No narrow accesses or ordinary loads. -/
def allowed (p : Int) : XInstr → Bool
  | .push r => 0 ≤ p && p < 6 && r != RSP
  | .pop r => 22 ≤ p && p < 28 && r != RSP
  | .st a s => p == 14 && a == 14 && s == 10
  | .movI .. | .lea .. | .leaS .. | .movR .. | .zero .. | .subR ..
  | .cmovb .. | .test .. | .jz .. | .jmp .. | .ret => true
  | _ => false

set_option maxRecDepth 4096 in
private theorem sites : reset.zipIdx.all (fun z => allowed z.2 z.1) := by decide

private theorem site {p i} (f : fetchX reset p = some i) : Local p i ∧ allowed p i := by
  unfold fetchX at f
  split at f <;> try contradiction
  rename_i hp
  have m : (i,p.toNat) ∈ reset.zipIdx :=
    List.mem_of_getElem? (i := p.toNat) (by simp only [List.getElem?_zipIdx,f,Nat.zero_add]; rfl)
  have a := List.all_eq_true.mp sites _ m
  simpa [Int.toNat_of_nonneg hp] using And.intro (lookup checked f) a

/-- The attempted virtual address and write flag before translation. Only
used together with `allowed`, so unsupported opcodes cannot pass silently. -/
def attempt (x : XSt) : XInstr → Option (Nat × Bool)
  | .push _ => some (x.r RSP - 8,true)
  | .pop _ => some (x.r RSP,false)
  | .st a _ => some (x.r a,true)
  | _ => none

def Slot (j : Tenant) (a : Nat) := stack j - 48 ≤ a ∧ a + 8 ≤ stack j

def Target (j : Tenant) (x : XSt) (i : XInstr) (a : Nat) : Prop :=
  match i with
  | .push _ | .pop _ => Slot j a
  | .st _ s => x.r s = 0 ∧ ∃ k < 1024, a = 8*(first j+k)
  | _ => False

private def Destination (j : Shape) (x : XSt) (i : XInstr) (a : Nat) : Prop :=
  match i with
  | .push _ | .pop _ => j.top - 48 ≤ a ∧ a + 8 ≤ j.top
  | .st _ s => x.r s = 0 ∧ ∃ k < j.count, a = 8*(j.base+k)
  | _ => False

private theorem bounds {j p x i a w} (h : Inv j p x) (ok : allowed p i)
    (e : attempt x i = some (a,w)) : a % 8 = 0 ∧ Destination j x i a := by
  have big := j.big
  have align := j.align
  cases i <;> simp [attempt] at e
  case st r s =>
    simp [allowed] at ok
    obtain ⟨⟨rfl,rfl⟩,rfl⟩ := ok
    simp [Inv] at h
    exact ⟨by omega,by omega,x.r 3 - j.base,by omega,by omega⟩
  all_goals
    simp [allowed] at ok
    have sp := h.1
    simp [Destination]
    split at sp <;> omega

private theorem covers {j x i a} (h : Destination j x i a) {d : Nat} (hd : d < 8) :
    j.region (a+d) := by
  cases i <;> simp [Destination] at h
  case st =>
    obtain ⟨_,k,hk,rfl⟩ := h
    exact j.words k hk d hd
  all_goals apply j.slots <;> omega

private def Warm (j : Shape) (x : XSt) := ∀ a, j.region a → ∀ w, Hit x.m a w
private def Frame (j : Shape) (x y : XSt) := ∀ a, ¬j.region a → y.m.mem a = x.m.mem a

private theorem update {j : Shape} {x y : XSt} {a v : Nat} (ha : j.region a)
    (eq : y.m.mem = X86.upd x.m.mem a v) : Frame j x y := by
  intro b hb
  have ne : b ≠ a := fun h => hb (h.symm ▸ ha)
  simp [eq,X86.upd,ne]

set_option maxHeartbeats 800000 in
private theorem advance {j p x i q} (h : Inv j p x) (warm : Warm j x)
    (f : fetchX reset p = some i) (n : next i p x = some q) :
    Inv j q (exec1 i x) ∧ Stable x (exec1 i x) ∧ Frame j x (exec1 i x) := by
  obtain ⟨loc,ok⟩ := site f
  have step := fun v => loc j x v q h n
  have use : ∀ a w, attempt x i = some (a,w) → j.region a := fun a w e =>
    covers (bounds h ok e).2 (d := 0) (by decide)
  cases i <;> simp [allowed] at ok
  case push r =>
    have ha := use (x.r RSP - 8) true rfl
    have tr := translate (m := (x.set RSP (x.r RSP - 8)).m) (warm _ ha true)
    have eq : (x.set RSP (x.r RSP - 8)).m.reg RSP = x.r RSP - 8 := by
      change (x.set RSP _).r RSP = _; simp
    simp only [exec1,x86,X86.step,eq,tr]
    exact ⟨step 0,⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,update ha rfl⟩
  case pop r =>
    have ha := use (x.r RSP) false rfl
    have tr := translate (m := x.m) (a := x.m.reg RSP) (warm _ ha false)
    simp only [exec1,x86,X86.step,tr]
    exact ⟨step (x.m.mem (x.r RSP)),⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,fun _ _ => rfl⟩
  case st r s =>
    have ha := use (x.r r) true rfl
    have tr := translate (m := x.m) (a := x.m.reg r) (warm _ ha true)
    simp only [exec1,x86,X86.step,tr]
    exact ⟨step 0,⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,update ha rfl⟩
  case cmovb =>
    refine ⟨step 0,?_⟩
    simp only [exec1]; split <;> exact ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,fun _ _ => rfl⟩
  all_goals exact ⟨step 0,⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,fun _ _ => rfl⟩

private theorem follow {j p x q y k} (h : Inv j p x) (warm : Warm j x)
    (run : XSteps reset p x q y k) : Inv j q y ∧ Stable x y ∧ Frame j x y := by
  induction run with
  | refl => exact ⟨h,⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,fun _ _ => rfl⟩
  | step f n _ ih =>
    obtain ⟨h',s,m⟩ := advance h warm f n
    obtain ⟨r,t,u⟩ := ih h' (fun a ha w => s.hit (warm a ha w))
    exact ⟨r,s.trans t,fun a ha => (u a ha).trans (m a ha)⟩

/-- Startup reset spills and the fourteen words cleared before launch. -/
def Startup (a : Nat) :=
  (0x10cf08 ≤ a ∧ a < 0x10cf38) ∨ (0x600200 ≤ a ∧ a < 0x600270)

private theorem project {j : Shape} {x : XSt} {p y k} (init : Inv j 0 x)
    (hot : Warm j x) (run : XSteps reset 0 x p y k) :
    Stable x y ∧ Frame j x y ∧
    ∀ i, fetchX reset p = some i → allowed p i ∧ ∀ a w, attempt y i = some (a,w) →
      a % 8 = 0 ∧ ∀ d < 8, j.region (a+d) ∧
        X86.xlate y.m (a+d) w = (some (a+d),y.m.tlb,0,y.m.mem) := by
  obtain ⟨h,s,m⟩ := follow init hot run
  refine ⟨s,m,?_⟩
  intro i f
  have ok := (site f).2
  refine ⟨ok,?_⟩
  intro a w e
  obtain ⟨aligned,t⟩ := bounds h ok e
  refine ⟨aligned,?_⟩
  intro d hd
  have u := covers t hd
  exact ⟨u,translate (s.hit (hot _ u w))⟩

/-- The same instruction invariant for any bounded range. The caller
chooses the allowed bytes and must supply a hit for every one, including
all six save slots. No suffix or successful-return hypothesis is needed. -/
theorem bounded {x : XSt} {top base count : Nat} {region : Nat → Prop} {p y k}
    (sp : x.r RSP = top) (arg : x.r 7 = base) (len : x.r 6 = count)
    (big : 48 ≤ top) (align : top % 8 = 0) (small : count ≤ 1024)
    (slots : ∀ a, top - 48 ≤ a → a < top → region a)
    (words : ∀ i, i < count → ∀ d, d < 8 → region (8*(base+i)+d))
    (hot : ∀ a, region a → ∀ w, Dispatch.Low.Hit x.m a w)
    (run : XSteps reset 0 x p y k) :
    Dispatch.Low.Stable x y ∧ (∀ a, ¬region a → y.m.mem a = x.m.mem a) ∧
    ∀ i, fetchX reset p = some i → allowed p i ∧ ∀ a w, attempt y i = some (a,w) →
      a % 8 = 0 ∧ ∀ d < 8, region (a+d) ∧
        X86.xlate y.m (a+d) w = (some (a+d),y.m.tlb,0,y.m.mem) := by
  let j : Shape := ⟨top,base,count,region,big,align,small,slots,words⟩
  have init : Inv j 0 x := by simp [Inv,j,sp,arg,len]
  exact project init hot run

#print axioms bounded

theorem startup {x : XSt} {p y k} (sp : x.r RSP = 0x10cf38) (arg : x.r 7 = 0xc0040)
    (len : x.r 6 = 14) (hot : ∀ a, Startup a → ∀ w, Dispatch.Low.Hit x.m a w)
    (run : XSteps reset 0 x p y k) :
    Dispatch.Low.Stable x y ∧ (∀ a, ¬Startup a → y.m.mem a = x.m.mem a) ∧
    ∀ i, fetchX reset p = some i → allowed p i ∧ ∀ a w, attempt y i = some (a,w) →
      a % 8 = 0 ∧ ∀ d < 8, Startup (a+d) ∧
        X86.xlate y.m (a+d) w = (some (a+d),y.m.tlb,0,y.m.mem) := by
  exact bounded sp arg len (by decide) (by decide) (by decide)
    (fun _ lo hi => Or.inl ⟨lo,hi⟩) (by intros; right; omega) hot run

-- A dirty writable identity hit covers either access on the same low page.
private theorem pageHit {m a b} (h : Hit m a true) (low : b < X86.KBASE)
    (eq : X86.vpn b = X86.vpn a) (w : Bool) : Hit m b w := by
  obtain ⟨_,f,look,dirty,perm,pa⟩ := h
  refine ⟨low,f,by rw [eq]; exact look,?_,?_,?_⟩
  · cases w <;> first | rfl | exact dirty
  · cases w
    · simp [X86.allowed] at perm ⊢
      grind
    · exact perm
  · unfold X86.vpn at eq; omega

private theorem callWarm {j x} (h : Call j x) : Warm (tenant j) x := by
  intro a ha
  rcases ha with data | ⟨lo,hi⟩
  · unfold privateByte at data
    have small : root j ≤ 269 := by cases j <;> decide
    apply pageHit (h.data ((a / 4096 - (root j + 4))*512) (by omega))
    · unfold X86.KBASE; omega
    · unfold X86.vpn first; omega
  · exact h.slots a lo hi

/-- Every tenant reset prefix needs only the call's cached hits, not a walk. -/
theorem call {j x p y k} (h : Call j x) (run : XSteps reset 0 x p y k) :
    Dispatch.Low.Stable x y ∧ (∀ a, ¬used j a → y.m.mem a = x.m.mem a) ∧
    ∀ i, fetchX reset p = some i → allowed p i ∧ ∀ a w, attempt y i = some (a,w) →
      a % 8 = 0 ∧ ∀ d < 8, used j (a+d) ∧
        X86.xlate y.m (a+d) w = (some (a+d),y.m.tlb,0,y.m.mem) := by
  have init : Inv (tenant j) 0 x := by simp [Inv,tenant,h.sp,h.arg,h.count]
  exact project init (callWarm h) run

/-- Excludes the peer's entire ten-frame allocation (including its stack),
both paging regions and the return address. -/
theorem isolated {j a} (h : used j a) :
    (a < root (peer j)*4096 ∨ (root (peer j)+10)*4096 ≤ a) ∧
    (root j+4)*4096 ≤ a ∧ a < stack j := by
  cases j <;> simp [used,privateByte,stack,peer,root] at * <;> omega

private theorem reach {b j x p y k} (ok : PairedImage.accept b) (e : Prepared b j x)
    (run : XSteps reset 0 x p y k) : Inv (tenant j) p y ∧ Active j y ∧ Frame (tenant j) x y := by
  have active : Active j x := ⟨(linked ok j x).2.mp e.path,e.cpl,e.warm⟩
  have arg : x.r 7 = first j := by
    rw [e.ptr,(Placement.saved e.layout).1]; cases j <;> rfl
  have init : Inv (tenant j) 0 x := by simp [Inv,tenant,e.sp,arg,e.len]
  obtain ⟨h,s,m⟩ := follow init (fun _ ha => active.hit ha) run
  have keep : ∀ a, a < (root j+4)*4096 → y.m.mem a = x.m.mem a := by
    intro a ha; exact m a (fun u => Nat.not_le.mpr ha (isolated u).2.1)
  obtain ⟨cr,f,g,l⟩ := active.tables
  refine ⟨h,⟨⟨s.cr3.trans cr,?_,?_,?_⟩,s.cpl.trans active.supervisor,?_⟩,m⟩
  · exact (keep _ (by omega)).trans f
  · exact (keep _ (by omega)).trans g
  · exact (keep _ (by omega)).trans l
  · intro a ha; rw [s.tlb,X86.pcid,s.cr3]; exact active.warm a ha

/-- No completed-run hypothesis. Even transient changes to memory outside
`used` are excluded at all sequential instruction boundaries. -/
theorem every_prefix {b j x p y k} (ok : PairedImage.accept b) (e : Prepared b j x)
    (run : XSteps reset 0 x p y k) :
    b.extract 0x1cb0 (0x1cb0+100) = ⟨resetBytes.toArray⟩ ∧ Active j y ∧
    loaded b j y ∧ (∀ a, ¬used j a → y.m.mem a = x.m.mem a) ∧
    ∀ i, fetchX reset p = some i → allowed p i := by
  obtain ⟨_,h,m⟩ := reach ok e run
  obtain ⟨text,eq⟩ := linked ok j y
  exact ⟨text,h,eq.mpr h.tables,m,fun _ f => (site f).2⟩

/-- Includes all eight bytes, not only the aligned cell key. Cached data
translation is identity and agrees with a fresh architectural walk. -/
theorem every_attempt {b j x p y k i a w} (ok : PairedImage.accept b) (e : Prepared b j x)
    (run : XSteps reset 0 x p y k) (f : fetchX reset p = some i)
    (event : attempt y i = some (a,w)) :
    allowed p i ∧ a % 8 = 0 ∧ Target j y i a ∧
    ∀ d < 8, used j (a+d) ∧ a+d < X86.KBASE ∧
      (a+d < root (peer j)*4096 ∨ (root (peer j)+10)*4096 ≤ a+d) ∧
      (X86.walk y.m.mem y.m.cr3 (a+d)).1 = some (leaf j (a+d)) ∧
      X86.xlate y.m (a+d) w = (some (a+d),y.m.tlb,0,y.m.mem) := by
  obtain ⟨inv,h,_⟩ := reach ok e run
  have siteOK := (site f).2
  obtain ⟨align,t⟩ := bounds inv siteOK event
  refine ⟨siteOK,align,?_,?_⟩
  · cases i <;> exact t
  intro d hd
  have u : used j (a+d) := covers t hd
  have hit := h.hit u w
  have lo := (isolated u).2.2
  have small : stack j < 2^21 := by cases j <;> decide
  exact ⟨u,hit.1,(isolated u).1,walk h.tables (Nat.lt_trans lo small),translate hit⟩

end FormLang.Backend.X64.Scrub.Low.Access
