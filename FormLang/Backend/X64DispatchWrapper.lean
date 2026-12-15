import FormLang.Backend.X64StackLow

/-! The production dispatcher at low identity-mapped addresses. The stack
and the three argument addresses must have cached permissions. No direct-map
assumption, asynchronous interrupts or instruction-fetch model. -/
namespace FormLang.Backend.X64.Dispatch.Low
open Architecture.BootDispatch

private theorem extend {P : List XInstr} (post : List XInstr) {a b : Int}
    {s t : XSt} {n : Nat} (h : XSteps P a s b t n) : XSteps (P ++ post) a s b t n := by
  induction h with
  | refl => exact .refl
  | @step pc t i _ _ _ _ hf hn _ ih =>
    refine .step ?_ hn ih
    unfold fetchX at hf ⊢
    split at hf
    · next pos =>
      have lt : pc.toNat < P.length := by
        exact List.getElem?_eq_some_iff.mp hf |>.choose
      rw [ite_eq_left pos,List.getElem?_append_left lt]; exact hf
    · contradiction

def wrappedCode (P : List XInstr) := pro 0 ++ P ++ epi ++ [.ret]

def stopPC (P : List XInstr) : Int := (7 + (P.length : Int)) + 6

private theorem wrap {P : List XInstr} {s t : XSt} {n : Nat}
    (h : XSteps P 0 (execL (pro 0) s) P.length t n) :
    XSteps (wrappedCode P) 0 s (stopPC P) (execL epi t) (7+n+6) := by
  have a : XSteps (wrappedCode P) 0 s 7 (execL (pro 0) s) 7 :=
    run_seq _ (P ++ epi ++ [.ret]) (pro 0) [] s (by simp [wrappedCode]) (by decide)
  have b : XSteps (wrappedCode P) 7 (execL (pro 0) s) (7+P.length : Int) t n := by
    simp only [wrappedCode,List.append_assoc]
    exact (extend (epi ++ [.ret]) h).shift (pro 0)
  have c : XSteps (wrappedCode P) (7+P.length : Int) t (stopPC P) (execL epi t) 6 := by
    have r := run_seq (wrappedCode P) [.ret] epi (pro 0 ++ P) t rfl (by decide)
    simpa [stopPC,show (pro 0).length = 7 by rfl,
      show epi.length = 6 by rfl] using r
  exact (a.trans b).trans c

private theorem body_sp {a b : Int} {s t : XSt} {n : Nat} (h : XSteps body a s b t n) :
    t.r RSP = s.r RSP := by
  induction h with
  | refl => rfl
  | @step pc t i _ _ _ _ hf _ _ ih =>
    rw [ih]
    have mem : i ∈ body := by
      unfold fetchX at hf
      split at hf
      · obtain ⟨_,eq⟩ := List.getElem?_eq_some_iff.mp hf
        rw [← eq]; exact List.getElem_mem _
      · contradiction
    simp only [body,List.mem_cons,List.mem_nil_iff,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      first | rfl | (simp only [exec1,x86,X86.step]; split <;> rfl)

private theorem returned {s v : XSt} {n : Nat} {P : List XInstr} {pc : Int} (run : XSteps P 0 s pc v n)
    (restored : ∀ r ∈ saved, v.r r = s.r r) (sp : v.r RSP = s.r RSP)
    (rip ra : UInt64) (he : Hardware.SysVLeaf.entry (proj s rip)) :
    Hardware.SysVLeaf.returned (proj s rip) (proj (exec1 .ret v) ra) ra := by
  refine ⟨?_,?_,rfl,?_⟩
  · intro g hg
    simp only [Hardware.SysVLeaf.saved,List.mem_cons,List.mem_nil_iff,or_false] at hg
    rcases hg with rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [proj,gnum,exec1,RSP,restored 3 (by decide),restored 5 (by decide),
        restored 12 (by decide),restored 13 (by decide),restored 14 (by decide),restored 15 (by decide)]
  · change v.r 4 = s.r 4 at sp
    simp [proj,gnum,exec1,RSP,sp]
  · simp [proj,exec1,run.df]; exact he.2

/-- A byte address outside the six save slots and the return slot. -/
def Outside (s : XSt) (p : Nat) := p < s.r RSP - 48 ∨ s.r RSP + 8 ≤ p

structure WrappedEntry (s : XSt) : Prop where
  stack : 48 ≤ s.r RSP
  stackHit : ∀ k, k < 6 → ∀ w, Hit s.m (s.r RSP - 8*(k+1)) w
  returnHit : Hit s.m (s.r RSP) false
  sep : s.r 6 ≠ s.r 7
  current : Hit s.m (8*s.r 7) true
  peer : Hit s.m (8*s.r 6) false
  dest : Hit s.m (8*s.r 1) true
  curOut : Outside s (8*s.r 7)
  peerOut : Outside s (8*s.r 6)
  destOut : Outside s (8*s.r 1)

/-- What is needed from the prologue, independently of the body branch. -/
private structure Pushed (s u : XSt) : Prop where
  entry : Entry u
  sp : u.r RSP = s.r RSP - 48
  args : ∀ r, r ≠ RSP → r ≠ GP → u.r r = s.r r
  slots : ∀ k (hk : k < saved.length), u.m.mem (s.r RSP - 8*(k+1)) = s.r saved[k]
  frame : ∀ p, p < s.r RSP - 48 ∨ s.r RSP ≤ p → u.m.mem p = s.m.mem p
  stable : Stable s u

private theorem Pushed.result {s u : XSt} (h : Pushed s u) (e : WrappedEntry s) :
    u.m.mem (8*u.r 6) = s.m.mem (8*s.r 6) ∧
    (∀ a, s.r RSP - 48 ≤ a → a ≤ s.r RSP → writes u a = u.m.mem a) ∧
    (∀ a, Outside s a → writes u a = writes s a) := by
  have cur := e.curOut
  have peer := e.peerOut
  have dst := e.destOut
  unfold Outside at cur peer dst
  have read := h.frame (8*s.r 6) (by omega)
  simp only [writes,h.args 1 (by decide) (by decide),h.args 2 (by decide) (by decide),
    h.args 6 (by decide) (by decide),h.args 7 (by decide) (by decide),read,true_and]
  constructor
  · intro a lo hi
    simp only [X86.upd,ite_eq_right (show a ≠ 8*s.r 1 by omega),
      ite_eq_right (show a ≠ 8*s.r 7 by omega)]
  · intro a out
    unfold Outside at out
    simp only [X86.upd,h.frame a (by omega)]

private theorem restore {s v z : XSt} (enough : 48 ≤ s.r RSP)
    (sp : v.r RSP = s.r RSP - 48)
    (slots : ∀ k (hk : k < saved.length), v.m.mem (s.r RSP - 8*(k+1)) = s.r saved[k])
    (popped : ∀ k (hk : k < saved.reverse.length),
      z.r saved.reverse[k] = v.m.mem (v.r RSP + 8*k)) : ∀ r ∈ saved, z.r r = s.r r := by
  intro r mem
  obtain ⟨k,hk,eq⟩ := List.mem_iff_getElem.mp mem
  subst r
  have len : saved.length = 6 := rfl
  have p := popped (5-k) (by rw [List.length_reverse]; omega)
  simp only [List.getElem_reverse,show saved.length - 1 - (5-k) = k by omega,sp,
    show s.r RSP - 48 + 8*(5-k) = s.r RSP - 8*(k+1) by omega, slots k hk] at p
  exact p

private theorem prologue {s : XSt} (e : WrappedEntry s) : Pushed s (execL (pro 0) s) := by
  obtain ⟨regs,slots,frame,ctx⟩ := Low.pushes saved s (by decide) e.stack
    (fun k hk => e.stackHit k hk true)
  have eq : execL (pro 0) s = (execL (saved.map .push) s).set GP 0 := by
    rw [pro,execL_append]; rfl
  rw [eq]
  generalize execL (saved.map .push) s = x at regs slots frame ctx ⊢
  refine ⟨⟨?_,?_,?_,?_,?_⟩,?_,?_,slots,frame,⟨ctx.tlb,ctx.cr3,ctx.cpl,ctx.smap,ctx.ac,ctx.pkru⟩⟩
  · simp [GP]
  · simp [regs,RSP,GP]; exact e.sep
  · simp [regs,RSP,GP]; exact ctx.hit e.current
  · simp [regs,RSP,GP]; exact ctx.hit e.peer
  · simp [regs,RSP,GP]; exact ctx.hit e.dest
  · simp [regs,RSP,GP,saved]
  · intro r hr hg; simp [regs,hr,hg]

private theorem wrap_context (P : List XInstr) (cost : Nat → Nat)
    (cert : ∀ u, Entry u → ∃ v, XSteps P 0 u P.length v (cost (u.m.mem (8*u.r 6))) ∧
        v.m.mem = writes u ∧ Preserved u v ∧ v.r RSP = u.r RSP)
    (stop : fetchX (wrappedCode P) (stopPC P) = some .ret)
    {s : XSt} (e : WrappedEntry s) (rip : UInt64)
    (he : Hardware.SysVLeaf.entry (proj s rip)) :
    let ra := UInt64.ofNat (s.m.mem (s.r RSP))
    ∃ z, XSteps (wrappedCode P) 0 s (stopPC P) z (7 + cost (s.m.mem (8*s.r 6)) + 6) ∧
      fetchX (wrappedCode P) (stopPC P) = some .ret ∧ z.r RSP = s.r RSP ∧
      X86.xlate z.m (z.r RSP) false = (some (s.r RSP),z.m.tlb,0,z.m.mem) ∧
      z.m.mem (z.r RSP) = s.m.mem (s.r RSP) ∧
      Hardware.SysVLeaf.returned (proj s rip) (proj (exec1 .ret z) ra) ra ∧
      (∀ a, Outside s a → z.m.mem a = writes s a) ∧
      Stable s z := by
  intro ra
  let u := execL (pro 0) s
  have hu : Pushed s u := prologue e
  obtain ⟨read,frame,out⟩ := hu.result e
  obtain ⟨v,bodyRun,vm,preserved,spBody⟩ := cert u hu.entry
  have vsp := spBody.trans hu.sp
  have hits (a w) (h : Hit s.m a w) : Hit v.m a w := preserved.hit (hu.stable.hit h)
  have enough := e.stack
  have popHit (k : Nat) (hk : k < saved.reverse.length) : Hit v.m (v.r RSP + 8*k) false := by
    change k < 6 at hk
    rw [vsp,show s.r RSP - 48 + 8*k = s.r RSP - 8*((5-k)+1) by omega]
    exact hits _ _ (e.stackHit (5-k) (by omega) false)
  obtain ⟨sp,popped,_,mem,stable⟩ := Low.pops saved.reverse v (by decide) (by decide) popHit
  let z := execL epi v
  have zsp : z.r RSP = s.r RSP := sp.trans (by rw [vsp]; change s.r RSP - 48 + 48 = _; omega)
  have zm : z.m.mem = writes u := mem.trans vm
  have restored : ∀ r ∈ saved, z.r r = s.r r := by
    refine restore enough vsp ?_ popped
    intro k hk
    change k < 6 at hk
    rw [vm,frame _ (by omega) (by omega),hu.slots k hk]
  rw [read] at bodyRun
  have run := wrap bodyRun
  have bodyCtx : Stable u v :=
    ⟨preserved.tlb,preserved.cr3,preserved.cpl,preserved.smap,preserved.ac,preserved.pkru⟩
  have all := hu.stable.trans (bodyCtx.trans stable)
  refine ⟨z,run,stop,zsp,?_,?_,returned run restored zsp rip ra he,?_,all⟩
  · rw [zsp]; exact translate (all.hit e.returnHit)
  · rw [zsp,zm,frame _ (by omega) (by omega),hu.frame _ (by omega)]
  · intro a ha; rw [zm,out a ha]

/-- An alternative native body can reuse the wrapper proof when it has the
same ordered footprint, stack discipline and cached translation effects. -/
theorem wrap_plan (P : List XInstr) (cost : Nat → Nat)
    (cert : ∀ u, Entry u → ∃ v, XSteps P 0 u P.length v (cost (u.m.mem (8*u.r 6))) ∧
        v.m.mem = writes u ∧ Preserved u v ∧ v.r RSP = u.r RSP)
    (stop : fetchX (wrappedCode P) (stopPC P) = some .ret)
    {s : XSt} (e : WrappedEntry s) (rip : UInt64)
    (he : Hardware.SysVLeaf.entry (proj s rip)) :
    let ra := UInt64.ofNat (s.m.mem (s.r RSP))
    ∃ z, XSteps (wrappedCode P) 0 s (stopPC P) z (7 + cost (s.m.mem (8*s.r 6)) + 6) ∧
      fetchX (wrappedCode P) (stopPC P) = some .ret ∧ z.r RSP = s.r RSP ∧
      X86.xlate z.m (z.r RSP) false = (some (s.r RSP),z.m.tlb,0,z.m.mem) ∧
      z.m.mem (z.r RSP) = s.m.mem (s.r RSP) ∧
      Hardware.SysVLeaf.returned (proj s rip) (proj (exec1 .ret z) ra) ra ∧
      (∀ a, Outside s a → z.m.mem a = writes s a) ∧
      (∀ a w, Hit s.m a w → Hit z.m a w) := by
  obtain ⟨z,run,ret,sp,tr,addr,abi,mem,ctx⟩ := wrap_context P cost cert stop e rip he
  exact ⟨z,run,ret,sp,tr,addr,abi,mem,fun _ _ h => ctx.hit h⟩

/-- The same wrapper also preserves the translation and protection context.
This does not imply equality of the paging-structure or data caches. -/
theorem wrapped_stable {s : XSt} (e : WrappedEntry s) (rip : UInt64)
    (he : Hardware.SysVLeaf.entry (proj s rip)) :
    let ra := UInt64.ofNat (s.m.mem (s.r RSP))
    ∃ z, XSteps program 0 s 24 z (7 + ticks (s.m.mem (8*s.r 6)) + 6) ∧
      fetchX program 24 = some .ret ∧ z.r RSP = s.r RSP ∧
      X86.xlate z.m (z.r RSP) false = (some (s.r RSP),z.m.tlb,0,z.m.mem) ∧
      z.m.mem (z.r RSP) = s.m.mem (s.r RSP) ∧
      Hardware.SysVLeaf.returned (proj s rip) (proj (exec1 .ret z) ra) ra ∧
      (∀ a, Outside s a → z.m.mem a = writes s a) ∧
      Stable s z := by
  apply wrap_context body ticks _ rfl e rip he
  intro u h
  obtain ⟨v,r,m,p⟩ := Low.run h
  exact ⟨v,r,m,p,body_sp r⟩

/-- Execution of the selected branch in the 25-instruction program stops
at RET, whose stack word is translated and checked separately. The protected
frame includes the caller's return slot. No incoming GP value is required. -/
theorem wrapped {s : XSt} (e : WrappedEntry s) (rip : UInt64)
    (he : Hardware.SysVLeaf.entry (proj s rip)) :
    let ra := UInt64.ofNat (s.m.mem (s.r RSP))
    ∃ z, XSteps program 0 s 24 z (7 + ticks (s.m.mem (8*s.r 6)) + 6) ∧
      fetchX program 24 = some .ret ∧ z.r RSP = s.r RSP ∧
      X86.xlate z.m (z.r RSP) false = (some (s.r RSP),z.m.tlb,0,z.m.mem) ∧
      z.m.mem (z.r RSP) = s.m.mem (s.r RSP) ∧
      Hardware.SysVLeaf.returned (proj s rip) (proj (exec1 .ret z) ra) ra ∧
      (∀ a, Outside s a → z.m.mem a = writes s a) ∧
      (∀ a w, Hit s.m a w → Hit z.m a w) := by
  obtain ⟨z,run,ret,sp,tr,addr,abi,mem,ctx⟩ := wrapped_stable e rip he
  exact ⟨z,run,ret,sp,tr,addr,abi,mem,fun _ _ h => ctx.hit h⟩

end FormLang.Backend.X64.Dispatch.Low
