import FormLang.Backend.X64GuestResume

/-! Data accesses in the actual lowered body, up to the boundary before RET.
The image walk and the live machine translation are distinct obligations.
Instruction fetch, the caller's stack and any interrupt handler are out of scope. -/
namespace FormLang.Backend.X64.Guest.Access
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

-- The register proof is independent of the loaded value and cache updates.
private def effect (i : XInstr) (x : XSt) (v : Nat) : XSt :=
  match i with
  | .ld d _ => x.set d v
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
    all_goals first | exact h | omega | skip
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

-- Whitelist register/control instructions and just one full-width load.
def allowed (p : Int) : XInstr → Bool
  | .ld d a => p == 10 && d == 11 && a == 14
  | .movI .. | .lea .. | .leaS .. | .movR .. | .zero .. | .subR ..
  | .cmovb .. | .test .. | .jz .. | .jmp .. | .ret => true
  | _ => false

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem sites : guestProgram.zipIdx.all (fun z => allowed z.2 z.1) := by decide

private theorem site {p i} (f : fetchX guestProgram p = some i) : Local p i ∧ allowed p i := by
  unfold fetchX at f
  split at f <;> try contradiction
  rename_i hp
  have m : (i,p.toNat) ∈ guestProgram.zipIdx :=
    List.mem_of_getElem? (i := p.toNat) (by simp [List.getElem?_zipIdx,f])
  have a := List.all_eq_true.mp sites _ m
  simpa [Int.toNat_of_nonneg hp] using And.intro (lookup checked f) a


private theorem advance {t n p i x r} (hn : n ≤ 256) (b : Budget t n p x)
    (hit : Hit t x.m) (f : fetchX guestProgram p = some i) (a : next i p x = some r) :
    Budget t n r (exec1 i x) ∧ fixed (exec1 i x) = fixed x := by
  obtain ⟨loc,ok⟩ := site f
  have step := fun v => loc t n x v r hn b a
  cases i <;> simp [allowed] at ok
  case ld d u =>
    obtain ⟨⟨rfl,rfl⟩,rfl⟩ := ok
    simp [Budget] at b
    obtain ⟨_,_,lo,bound,ne,addr⟩ := b
    let j := x.r 6 - cursor t
    have hj : j < 256 := by unfold j; omega
    have eq : x.r 14 = 8 * (cursor t + j) := by unfold j; omega
    have tr := (translate hit hj).2
    rw [← eq] at tr
    unfold XSt.r at tr
    simp only [exec1,x86,X86.step,tr]
    exact ⟨step (x.m.mem (dataPA t + 24 + 8*j)),rfl⟩
  case cmovb => exact ⟨step 0,by simp only [exec1]; split <;> rfl⟩
  all_goals exact ⟨step 0,rfl⟩

private theorem follow {t n p x q y k} (hn : n ≤ 256) (b : Budget t n p x)
    (hit : Hit t x.m) (run : XSteps guestProgram p x q y k) :
    Budget t n q y ∧ Hit t y.m ∧ fixed y = fixed x := by
  induction run with
  | refl => exact ⟨b,hit,rfl⟩
  | @step p x i r _ _ _ f a _ ih =>
    obtain ⟨b',eq⟩ := advance hn b hit f a
    have h : Hit t (fixed x) := hit
    rw [← eq] at h
    obtain ⟨c,d,e⟩ := ih b' h
    exact ⟨c,d,e.trans eq⟩

/-- At any instruction boundary the original physical memory and translation
context are unchanged. The load site has an in-range, unshifted word pointer. -/
theorem every_prefix {b t} {q : Request} {x p y k} (hn : q.code.length ≤ 256) (e : Entry b t q x)
    (run : XSteps guestProgram 0 x p y k) :
    fixed y = fixed x ∧ Hit t y.m ∧ (p = 10 →
      ∃ j < q.code.length, y.r 14 = 8 * (cursor t + j)) := by
  have init : Budget t q.code.length 0 x := by
    simp [Budget,e.ptr,e.len,show x.r 15 = 0 from e.zero]
  obtain ⟨h,hit,eq⟩ := follow hn init e.hit run
  refine ⟨eq,hit,?_⟩
  rintro rfl
  simp [Budget] at h
  exact ⟨y.r 6 - cursor t,by omega,by omega⟩

/-- No store (including narrow stores or pushes), even syntactically. -/
theorem no_store {p i} (f : fetchX guestProgram p = some i) :
    allowed p i ∧ (∀ a s, i ≠ .st a s) ∧ (∀ k a s, i ≠ .stn k a s) ∧
    (∀ r, i ≠ .push r) ∧ (∀ r, i ≠ .pop r) ∧ (∀ k d a, i ≠ .ldz k d a) := by
  have h := (site f).2
  cases i <;> simp_all [allowed]

/-- Each byte is inside the actual request, not merely somewhere in the page.
The live translation agrees with the checked image walk byte for byte. -/
structure PayloadByte (b : ByteArray) (t : Tenant) (n : Nat) (m : X86.MSt)
    (v a : Nat) : Prop where
  low : v < X86.KBASE
  virtual : dataVA t + 24 ≤ v ∧ v < dataVA t + 24 + 8*n ∧ v < dataVA t + 4096
  physical : dataPA t + 24 ≤ a ∧ a < dataPA t + 24 + 8*n ∧ a < dataPA t + 4096
  privatePage : ∀ u, u ≠ t → a < dataPA u ∨ dataPA u + 4096 ≤ a
  live : X86.xlate m v false = (some a,m.tlb,0,m.mem)
  image : ∀ pa, Walk b (jobCR3 b t / 4096) .read v pa ↔ pa = a

private theorem byte {b t n m j i} (pages : KBootPages.accept b) (hit : Hit t m)
    (hn : n ≤ 256) (hj : j < n) (hi : i < 8) :
    PayloadByte b t n m (dataVA t + 24 + 8*j + i) (dataPA t + 24 + 8*j + i) := by
  let off := 24 + 8*j + i
  have ho : off < 4096 := by unfold off; omega
  rw [show dataVA t + 24 + 8*j + i = dataVA t + off by unfold off; omega,
      show dataPA t + 24 + 8*j + i = dataPA t + off by unfold off; omega]
  have facts : dataVA t + off < X86.KBASE ∧
      X86.vpn (dataVA t + off) = X86.vpn (dataVA t) ∧
      (dataVA t + off) % 4096 = off := by
    cases t <;> simp [dataVA,slot,X86.vpn,X86.KBASE] <;> omega
  refine ⟨facts.1,by unfold off; omega,by unfold off; omega,?_,?_,?_⟩
  · intro u hu
    cases t <;> cases u <;> first | exact (hu rfl).elim | (simp [dataPA,root]; omega)
  · obtain ⟨_,f,look,perm,addr⟩ := hit
    simp only [X86.xlate,Nat.not_le.mpr facts.1,ite_false,X86.hitOk,facts.2.1,
      look,Bool.not_false,Bool.true_or,ite_true,Option.getD_some,perm,addr,facts.2.2]
  · intro pa
    simp [data_walk pages t .read ho pa]

/-- Includes the actual load result and the physical address passed to memory. -/
structure Read (b : ByteArray) (t : Tenant) (q : Request) (p : Int) (y : XSt)
    (d a j : Nat) : Prop where
  site : p = 10 ∧ d = 11 ∧ a = 14
  index : j < q.code.length
  address : y.r a = dataVA t + 24 + 8*j
  translation : X86.xlate y.m (y.r a) false =
    (some (dataPA t + 24 + 8*j),y.m.tlb,0,y.m.mem)
  bytes : ∀ i < 8, PayloadByte b t q.code.length y.m (y.r a + i) (dataPA t + 24 + 8*j + i)
  word : y.m.mem (dataPA t + 24 + 8*j) = loadCode q.code j
  result : (exec1 (.ld d a) y).r d = loadCode q.code j

/-- Also covers arbitrary interruptions preserving the `ResumeAt` contract.
The register containing the effective address is live at this site. -/
theorem resumed_load {b t q x p y k d a} (h : Input b t q) (e : Entry b t q x)
    (tr : Resume.Trace t q.code.length 0 x p y k)
    (f : fetchX guestProgram p = some (.ld d a)) : ∃ j, Read b t q p y d a j := by
  have ok := (site f).2
  simp [allowed] at ok
  obtain ⟨⟨rfl,rfl⟩,rfl⟩ := ok
  obtain ⟨u,_,_,_,pre,same,_⟩ := Resume.simulation h e tr
  obtain ⟨eq,_,ptr⟩ := every_prefix h.len e pre
  obtain ⟨j,hj,addr⟩ := ptr rfl
  have low := (same.reg 14 (by decide)).symm.trans addr
  have va : y.r 14 = dataVA t + 24 + 8*j := by
    have baseEq : 8 * cursor t = dataVA t + 24 := by cases t <;> decide
    omega
  have xl := (translate same.hit (Nat.lt_of_lt_of_le hj h.len)).2
  rw [← low] at xl
  have mem := congrArg X86.MSt.mem eq
  change u.m.mem = x.m.mem at mem
  have word := (same.words j hj).symm
  rw [mem,e.payload j hj,h.payload j hj] at word
  refine ⟨j,⟨rfl,rfl,rfl⟩,hj,va,xl,?_,word,?_⟩
  · intro i hi
    rw [va]
    have pages := h.image
    simp only [Architecture.PairedImage.accept,Bool.and_eq_true] at pages
    exact byte pages.1.1 same.hit h.len hj hi
  · unfold XSt.r at xl ⊢
    simp only [exec1,x86,X86.step,xl,X86.upd,ite_true,word]

/-- Every ordinary low-level prefix is a trace with no interruptions. -/
theorem every_load {b t q x p y k d a} (h : Input b t q) (e : Entry b t q x)
    (run : XSteps guestProgram 0 x p y k)
    (f : fetchX guestProgram p = some (.ld d a)) : ∃ j, Read b t q p y d a j := by
  refine resumed_load (k := k) h e ?_ f
  clear e f
  generalize (0 : Int) = start at run ⊢
  induction run with
  | refl => exact .refl
  | step g a _ ih => exact .step g a ih

end FormLang.Backend.X64.Guest.Access
