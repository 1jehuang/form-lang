import FormLang.Sys.KReadyX64
import FormLang.Backend.X64StackLow

/-! Execution of the generated scheduler at its actual low GP, not a direct-map
surrogate. As in `Dispatch.Low`, the accessed words have cached, permitted
identity translations (including D for stores). The sequential model does not
cover instruction-fetch translation, concurrency or asynchronous interrupts.
The PC and instruction count run up to, but do not include, the terminal RET. -/
namespace FormLang.Sys.KReady.X64
open Isa Kernel Backend.X64
open Backend.X64.Dispatch.Low (Hit Stable touch put)

def addr (a : Nat) := base + 8*a

def view (x : XSt) : MSt :=
  ⟨fun r => x.r ((homeO (reg r)).getD 0), fun a => x.m.mem (addr a)⟩

/-- A scheduler word is outside both the six save slots and the return slot. -/
structure Slot (x : XSt) (a : Nat) : Prop where
  read : Hit x.m (addr a) false
  word : (view x).mem a < W
  away : addr a + 8 ≤ x.r RSP - 48 ∨ x.r RSP + 8 ≤ addr a

/-- No path or successful-execution hypothesis. RDI is N and RSI is D, in words.
Only CUR, links, flags and stack slots need translations. -/
structure Entry (x : XSt) (N i : Nat) : Prop where
  count : x.r 7 = N
  bound : N < W
  ring : Ring N (view x).mem
  index : i < N
  cursor : (view x).mem CUR = rec i
  current : Slot x CUR
  writable : Hit x.m (addr CUR) true
  link : ∀ j, j < N → Slot x (rec j + 3)
  flags : ∀ j, j < N → Slot x (rec j + x.r 6)
  stack : 48 ≤ x.r RSP
  saves : ∀ k, k < 6 → ∀ w, Hit x.m (x.r RSP - 8*(k+1)) w
  ra : Hit x.m (x.r RSP) false

def outside (x : XSt) (a : Nat) := a < x.r RSP - 48 ∨ x.r RSP ≤ a

private structure Frame (x y : XSt) : Prop where
  slots : ∀ k (hk : k < saved.length), y.m.mem (x.r RSP - 8*(k+1)) = x.r saved[k]
  other : ∀ p, outside x p → y.m.mem p = x.m.mem p

private theorem Frame.read {x y a} (f : Frame x y) (s : Slot x a) :
    y.m.mem (addr a) = (view x).mem a :=
  f.other _ (by have := s.away; unfold outside; omega)

private theorem push {x N i} (e : Entry x N i) :
    ∃ u, XSteps program 0 x 6 u 6 ∧ Frame x u ∧ Stable x u ∧
      ∀ q, u.r q = if q = RSP then x.r RSP - 48 else x.r q := by
  obtain ⟨regs, slots, other, ctx⟩ :=
    Dispatch.Low.pushes saved x (by decide) e.stack (fun k hk => e.saves k hk true)
  refine ⟨_, ?_, ⟨slots,other⟩,ctx,regs⟩
  exact run_seq _ (program.drop 6) (saved.map .push) [] x rfl (by decide)

private structure Loop (x y : XSt) (p n : Nat) : Prop where
  ctx : Stable x y
  sp : y.r RSP = x.r RSP - 48
  frame : Frame x y
  gp : y.r 15 = base
  cur : y.r 5 = CUR
  link : y.r 11 = 3
  one : y.r 3 = 1
  disp : y.r 6 = x.r 6
  ptr : y.r 10 = p
  found : y.r 0 = 0
  left : y.r 12 = n

private theorem start_loop {x N i} (e : Entry x N i) :
    ∃ y, XSteps program 0 x 14 y 14 ∧ Loop x y (rec i) N := by
  obtain ⟨v, save, frame, ctx, regs⟩ := push e
  have sp : v.r RSP = x.r RSP - 48 := by simp [regs]
  have disp : v.r 6 = x.r 6 := by simp [regs,RSP]
  have count : v.r 7 = N := by simp [regs,RSP,e.count]
  let u := (v.set 15 base).set 5 CUR
  let t := (touch (u.set 14 (addr CUR)) (addr CUR)).set 10 (rec i)
  let y := (((t.set 11 3).set 3 1).set 0 0).set 12 N
  refine ⟨y, ?_, ⟨⟨ctx.tlb,ctx.cr3,ctx.cpl,ctx.smap,ctx.ac,ctx.pkru⟩,sp,⟨frame.slots,frame.other⟩,
    rfl,rfl,rfl,rfl,disp,rfl,rfl,rfl⟩⟩
  refine save.trans (m := 8) ?_
  refine .step (i := .movI 15 base) rfl rfl (.step (i := .movI 5 CUR) rfl rfl
    (.step (i := .leaS 14 15 5) rfl rfl (.step (i := .ld 10 14) rfl rfl ?_)))
  change XSteps program 10 (exec1 (.ld 10 14) (u.set 14 (addr CUR))) 14 y 4
  rw [Dispatch.Low.load u 10 _ (ctx.hit e.current.read),
    show u.m.mem (addr CUR) = rec i from (frame.read e.current).trans e.cursor]
  refine .step (i := .movI 11 3) rfl rfl (.step (i := .movI 3 1) rfl rfl
    (.step (i := .movI 0 0) rfl rfl (.step (i := .lea 12 7 0) rfl rfl ?_)))
  change XSteps program 14 ((((t.set 11 3).set 3 1).set 0 0).set 12 (v.r 7 + 0)) 14 y 0
  rw [count]
  exact .refl

private theorem probe {x y N i k} (e : Entry x N i) (hk : k < N)
    (h : Loop x y (rec ((i+k)%N)) (N-k)) :
    ∃ z, XSteps program 14 y 23 z 9 ∧ Loop x z (rec (candidate N i k)) (N-k) ∧
      z.zf = decide (flag (view x).mem (x.r 6) (candidate N i k) = 0) := by
  let q := rec ((i+k)%N)
  let p := rec (candidate N i k)
  let a := addr (q+3)
  let b := addr (p + x.r 6)
  have link := e.link ((i+k)%N) (Nat.mod_lt _ (by omega))
  have nextRec : y.m.mem a = p := by
    rw [show a = addr (q+3) from rfl, h.frame.read link, e.ring _ (Nat.mod_lt _ (by omega)),
      Nat.mod_add_mod]
    rfl
  have ready := e.flags (candidate N i k) (Nat.mod_lt _ (by omega))
  have value : y.m.mem b = flag (view x).mem (x.r 6) (candidate N i k) := h.frame.read ready
  let t := (exec1 (.test 12) y).set 2 (q+3)
  let u := ((touch (t.set 14 a) a).set 10 p).set 1 (p+x.r 6)
  let z := exec1 (.test 8) ((touch (u.set 14 b) b).set 8 (y.m.mem b))
  refine ⟨z, ?_, ⟨⟨h.ctx.tlb,h.ctx.cr3,h.ctx.cpl,h.ctx.smap,h.ctx.ac,h.ctx.pkru⟩,h.sp,
    ⟨h.frame.slots,h.frame.other⟩,h.gp,h.cur,h.link,h.one,h.disp,rfl,h.found,h.left⟩, ?_⟩
  · refine .step (i := .test 12) rfl rfl (.step (i := .jz 20) (pc' := 16) rfl ?_ ?_)
    · simp [next,exec1,h.left,show N-k ≠ 0 by omega]
    refine .step (i := .lea 2 10 11) rfl rfl (.step (i := .leaS 14 15 2) rfl rfl
      (.step (i := .ld 10 14) rfl rfl ?_))
    change XSteps program 19 (exec1 (.ld 10 14)
      (((exec1 (.test 12) y).set 2 (y.r 10+y.r 11)).set 14 (y.r 15 + 8*(y.r 10+y.r 11)))) 23 z 4
    rw [h.ptr,h.link,h.gp]
    change XSteps program 19 (exec1 (.ld 10 14) (t.set 14 a)) 23 z 4
    rw [Dispatch.Low.load t 10 a (h.ctx.hit link.read),
      show t.m.mem a = p from nextRec]
    refine .step (i := .lea 1 10 6) rfl rfl (.step (i := .leaS 14 15 1) rfl rfl
      (.step (i := .ld 8 14) rfl rfl ?_))
    change XSteps program 22 (exec1 (.ld 8 14)
      ((((touch (t.set 14 a) a).set 10 p).set 1 (p+y.r 6)).set 14 (y.r 15 + 8*(p+y.r 6)))) 23 z 1
    rw [h.disp,h.gp]
    change XSteps program 22 (exec1 (.ld 8 14) (u.set 14 b)) 23 z 1
    rw [Dispatch.Low.load u 8 b (h.ctx.hit ready.read)]
    exact .step (i := .test 8) rfl rfl .refl
  · change decide (y.m.mem b = 0) = _
    rw [value]

private theorem skip {x y p n} (h : Loop x y p (n+1)) (small : n < W) (blocked : y.zf = true) :
    ∃ z, XSteps program 23 y 14 z 7 ∧ Loop x z p n := by
  let t := exec1 (.subR 14 3) (exec1 (.zero 13) (y.set 14 (y.r 12)))
  have cf : t.cf = false := by
    change decide (y.r 12 < y.r 3) = false
    simp [h.left,h.one]
  have value : t.r 14 = n := by
    change wr ((y.r 12 : Int) - y.r 3) = n
    rw [h.left,h.one]
    simpa using wr_nat small
  refine ⟨t.set 12 n, ?_, ⟨⟨h.ctx.tlb,h.ctx.cr3,h.ctx.cpl,h.ctx.smap,h.ctx.ac,h.ctx.pkru⟩,h.sp,
    ⟨h.frame.slots,h.frame.other⟩,h.gp,h.cur,h.link,h.one,h.disp,h.ptr,h.found,rfl⟩⟩
  refine .step (i := .jz 6) (pc' := 29) rfl (by simp [next,blocked])
    (.step (i := .movR 14 12) rfl rfl (.step (i := .zero 13) rfl rfl
      (.step (i := .subR 14 3) rfl rfl (.step (i := .cmovb 14 13) rfl rfl ?_))))
  change XSteps program 33 (exec1 (.cmovb 14 13) t) 14 (t.set 12 n) 2
  rw [exec1,cf,ite_eq_right (by decide)]
  refine .step (i := .movR 12 14) rfl rfl ?_
  rw [exec1,value]
  exact .step (i := .jmp (-20)) rfl rfl .refl

/-- After exactly the `k` blocked candidates in `First`, R10 is the previous
record, R12 is the remaining budget and the entire non-stack frame is intact. -/
private theorem prefix_run {x N i k} (e : Entry x N i) (hk : k ≤ N)
    (past : ∀ j, j < k → flag (view x).mem (x.r 6) (candidate N i j) = 0) :
    ∃ y, XSteps program 0 x 14 y (14+16*k) ∧ Loop x y (rec ((i+k)%N)) (N-k) := by
  induction k with
  | zero => simpa [Nat.mod_eq_of_lt e.index] using start_loop e
  | succ k ih =>
    obtain ⟨y, run, inv⟩ := ih (by omega) (fun j hj => past j (by omega))
    obtain ⟨z, step, checked, test⟩ := probe e (by omega) inv
    rw [past k (by omega)] at test
    rw [show N-k = N-(k+1)+1 by omega] at checked
    obtain ⟨v, back, nextInv⟩ := skip checked (by have := e.bound; omega) test
    rw [show 14+16*(k+1) = 14+16*k+9+7 by omega, ← Nat.add_assoc i k 1]
    exact ⟨v,(run.trans step).trans back,nextInv⟩

private structure Exit (x y : XSt) (found ptr : Nat) : Prop where
  ctx : Stable x y
  sp : y.r RSP = x.r RSP - 48
  slots : ∀ k (hk : k < saved.length), y.m.mem (x.r RSP - 8*(k+1)) = x.r saved[k]
  frame : ∀ a, outside x a → a ≠ addr CUR → y.m.mem a = x.m.mem a
  cursor : y.m.mem (addr CUR) = ptr
  result : y.r 0 = found
  record : y.r 10 = ptr
  left : y.r 12 = 0

private theorem accept {x y N i p n} (e : Entry x N i) (h : Loop x y p n) (nz : y.zf = false) :
    ∃ z, XSteps program 23 y 14 z 7 ∧ Exit x z 1 p := by
  let a := addr CUR
  let t := put (touch (y.set 14 a) a) a p
  let z := (t.set 0 1).set 12 0
  have mem : z.m.mem = X86.upd y.m.mem (addr CUR) p := rfl
  refine ⟨z, ?_, ⟨⟨h.ctx.tlb,h.ctx.cr3,h.ctx.cpl,h.ctx.smap,h.ctx.ac,h.ctx.pkru⟩,h.sp,
    ?_,?_,?_,rfl,h.ptr,rfl⟩⟩
  · refine .step (i := .jz 6) (pc' := 24) rfl (by simp [next,nz])
      (.step (i := .leaS 14 15 5) rfl rfl (.step (i := .st 14 10) rfl rfl ?_))
    change XSteps program 26 (exec1 (.st 14 10) (y.set 14 (y.r 15 + 8*y.r 5))) 14 z 4
    rw [h.gp,h.cur]
    change XSteps program 26 (exec1 (.st 14 10) (y.set 14 a)) 14 z 4
    rw [Dispatch.Low.store y 10 a (h.ctx.hit e.writable),show (y.set 14 a).r 10 = p from h.ptr]
    exact .step (i := .movI 0 1) rfl rfl (.step (i := .movI 12 0) rfl rfl
      (.step (i := .jmp 6) rfl rfl (.step (i := .jmp (-20)) rfl rfl .refl)))
  · intro k hk
    have := e.current.away
    have := e.stack
    change k < 6 at hk
    rw [mem,X86.upd,ite_eq_right (by omega),h.frame.slots k hk]
  · intro b out ne
    rw [mem,X86.upd,ite_eq_right ne,h.frame.other b out]
  · simp [mem,X86.upd]

private theorem restore {x y N i f p} (e : Entry x N i) (h : Exit x y f p) :
    ∃ z, XSteps program 14 y 41 z 8 ∧ Stable x z ∧ z.r RSP = x.r RSP ∧
      (∀ r ∈ saved, z.r r = x.r r) ∧ z.m.mem = y.m.mem ∧ z.r 0 = f ∧ z.r 10 = p := by
  let t := exec1 (.test 12) y
  have ctx : Stable x t := ⟨h.ctx.tlb,h.ctx.cr3,h.ctx.cpl,h.ctx.smap,h.ctx.ac,h.ctx.pkru⟩
  have sp : t.r RSP = x.r RSP - 48 := h.sp
  have enough := e.stack
  have slots (k : Nat) (hk : k < saved.reverse.length) : Hit t.m (t.r RSP + 8*k) false := by
    change k < 6 at hk
    rw [sp,show x.r RSP - 48 + 8*k = x.r RSP - 8*((5-k)+1) by omega]
    exact ctx.hit (e.saves (5-k) (by omega) false)
  obtain ⟨rsp, popped, keep, mem, stable⟩ := Dispatch.Low.pops saved.reverse t
    (by decide) (by decide) slots
  have ep : XSteps program 35 t 41 (execL (saved.reverse.map .pop) t) 6 :=
    run_seq _ [.ret] epi (program.take 35) t rfl (by decide)
  generalize execL (saved.reverse.map .pop) t = z at rsp popped keep mem stable ep
  refine ⟨z, .step (i := .test 12) rfl rfl (.step (i := .jz 20) rfl ?_ ep),
    ctx.trans stable, ?_, ?_, mem, (keep 0 (by decide) (by decide)).trans h.result,
    (keep 10 (by decide) (by decide)).trans h.record⟩
  · simp [next,exec1,h.left]
  · rw [rsp,sp]; change x.r RSP - 48 + 48 = x.r RSP; omega
  · intro r hr
    obtain ⟨k,hk,rfl⟩ := List.mem_iff_getElem.mp hr
    have len : saved.length = 6 := rfl
    have eq := popped (5-k) (by rw [List.length_reverse]; omega)
    simp only [List.getElem_reverse,show saved.length - 1 - (5-k) = k by omega,sp,
      show x.r RSP - 48 + 8*(5-k) = x.r RSP - 8*(k+1) by omega] at eq
    exact eq.trans (h.slots k hk)

def returnAddress (x : XSt) := UInt64.ofNat (x.m.mem (x.r RSP))

/-- A single outcome for the original scheduler, the permuted Form ISA and
the exact function decoded by `decoded`. The six save slots are private to
the call. The frame on all other physical memory excludes only CUR. -/
structure Native (x y : XSt) (s : MSt) (c : Cost Res) (ticks : Nat) : Prop where
  source : Ran (view x) s c
  allocated : Steps code 0 (perm (view x)) code.length (perm s) c
  run : XSteps program 0 x 41 y ticks
  ret : fetchX program 41 = some .ret
  stable : Stable x y
  sp : y.r RSP = x.r RSP
  preserved : ∀ r ∈ saved, y.r r = x.r r
  readable : X86.xlate y.m (y.r RSP) false = (some (x.r RSP),y.m.tlb,0,y.m.mem)
  slot : y.m.mem (y.r RSP) = x.m.mem (x.r RSP)
  abi : ∀ rip, Hardware.SysVLeaf.entry (proj x rip) →
    Hardware.SysVLeaf.returned (proj x rip) (proj (exec1 .ret y) (returnAddress x)) (returnAddress x)
  rax : y.r 0 = s.regs 20
  found : (proj (exec1 .ret y) (returnAddress x)).reg .rax = UInt64.ofNat (s.regs 20)
  ptr : y.r 10 = s.regs 17
  cursor : (view y).mem CUR = s.regs 17
  words : ∀ a, outside x (addr a) → (view y).mem a = s.mem a
  frame : ∀ a, outside x a → a ≠ addr CUR → y.m.mem a = x.m.mem a

private theorem returned {x z ticks} (run : XSteps program 0 x 41 z ticks)
    (sp : z.r RSP = x.r RSP) (regs : ∀ r ∈ saved, z.r r = x.r r)
    (rip : UInt64) (he : Hardware.SysVLeaf.entry (proj x rip)) :
    Hardware.SysVLeaf.returned (proj x rip) (proj (exec1 .ret z) (returnAddress x)) (returnAddress x) := by
  refine ⟨?_,?_,rfl,?_⟩
  · intro g hg
    simp only [Hardware.SysVLeaf.saved,List.mem_cons,List.mem_nil_iff,or_false] at hg
    rcases hg with rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [proj,gnum,exec1,RSP,regs 3 (by decide),regs 5 (by decide),regs 12 (by decide),
        regs 13 (by decide),regs 14 (by decide),regs 15 (by decide)]
  · change z.r 4 = x.r 4 at sp
    simp [proj,gnum,exec1,RSP,sp]
  · simp [proj,exec1,run.df]; exact he.2

private theorem finish {x y N i s c ticks} (e : Entry x N i) (src : Ran (view x) s c)
    (out : (∃ j, Selected (view x) s j) ∨ Idle (view x) s)
    (run : XSteps program 0 x 14 y ticks) (h : Exit x y (s.regs 20) (s.regs 17)) :
    ∃ z, Native x z s c (ticks+8) := by
  obtain ⟨z,tail,ctx,sp,regs,mem,found,ptr⟩ := restore e h
  have frame (a) (ha : outside x a) (ne : a ≠ addr CUR) : z.m.mem a = x.m.mem a := by
    rw [mem,h.frame a ha ne]
  have cur : (view z).mem CUR = s.regs 17 := by
    change z.m.mem (addr CUR) = _
    rw [mem,h.cursor]
  have path := run.trans tail
  refine ⟨z,src,(remapped src).1,path,rfl,ctx,sp,regs,?_,?_,returned path sp regs,found,?_,ptr,cur,?_,frame⟩
  · rw [sp]; exact Dispatch.Low.translate (ctx.hit e.ra)
  · rw [sp]; exact frame _ (.inr (Nat.le_refl _)) (by have := e.current.away; omega)
  · simp [proj,gnum,exec1,RSP,found]
  · intro a ha
    by_cases eq : a = CUR
    · rw [eq,cur]
      rcases out with ⟨_,_,p,m⟩ | ⟨_,p,m⟩ <;> simp [p,m,upd]
    · rw [(isolated e.ring out).1 a eq]
      exact frame _ ha (by unfold addr; omega)

/-- First nonzero flag in successor order, with 16 native instructions per
probe and 22 fixed instructions before RET. Includes the full-wrap case. -/
theorem selection {x N i} (e : Entry x N i)
    (ready : ∃ j, j < N ∧ flag (view x).mem (x.r 6) j ≠ 0) :
    ∃ k s y, k < N ∧ First (view x).mem (x.r 6) N i k ∧
      Selected (view x) s (candidate N i k) ∧ Native x y s (hitCost k) (22+16*(k+1)) := by
  obtain ⟨k,s,lt,first,src,out⟩ :=
    KReady.selection (view x) e.count e.ring e.index e.cursor ready
  obtain ⟨u,run,inv⟩ := prefix_run e (Nat.le_of_lt lt) first.2
  obtain ⟨v,step,checked,test⟩ := probe e lt inv
  have nz : v.zf = false := test.trans (decide_eq_false first.1)
  obtain ⟨w,back,done⟩ := accept e checked nz
  have path := (run.trans step).trans back
  obtain ⟨y,native⟩ := finish e src (.inl ⟨_,out⟩) path (by rw [out.1,out.2.1]; exact done)
  refine ⟨k,s,y,lt,first,out,?_⟩
  rw [show 22+16*(k+1) = 14+16*k+9+7+8 by omega]
  exact native

/-- After a complete blocked lap, RAX is zero and even CUR is unchanged. -/
theorem no_ready {x N i} (e : Entry x N i)
    (blocked : ∀ j, j < N → flag (view x).mem (x.r 6) j = 0) :
    ∃ s y, Idle (view x) s ∧ Native x y s (missCost N) (22+16*N) ∧
      ∀ a, outside x a → y.m.mem a = x.m.mem a := by
  obtain ⟨s,src,out⟩ := KReady.no_ready (view x) e.count e.ring e.index e.cursor blocked
  obtain ⟨w,path,h⟩ := prefix_run e (Nat.le_refl N) (fun _ _ =>
    blocked _ (Nat.mod_lt _ (by have := e.index; omega)))
  rw [Nat.add_mod_right,Nat.mod_eq_of_lt e.index,Nat.sub_self] at h
  have done : Exit x w (s.regs 20) (s.regs 17) := by
    rw [out.1,out.2.1]
    exact ⟨h.ctx,h.sp,h.frame.slots,fun a ha _ => h.frame.other a ha,
      h.frame.read e.current,h.found,h.ptr.trans e.cursor.symm,h.left⟩
  obtain ⟨y,native⟩ := finish e src (.inr out) path done
  rw [show 22+16*N = 14+16*N+8 by omega]
  refine ⟨s,y,out,native,fun a ha => ?_⟩
  by_cases eq : a = addr CUR
  · subst a; exact native.cursor.trans out.2.1
  · exact native.frame a ha eq

/-- The ELF producer, decoded instruction boundaries, and the complete native
run use the same generated program. N=16 implies at most 278 instructions to
RET, not a cycle or latency bound. No hypothesis on which flags are ready. -/
theorem execute {x N i} (e : Entry x N i) :
    readyObject = .ok (elfObj "form_ready" ⟨expected.toArray⟩) ∧
    Invoke.Decodes program expected ∧
    ∃ s y c ticks, Native x y s c ticks ∧ ticks ≤ 22+16*N ∧
      ((∃ k, k < N ∧ First (view x).mem (x.r 6) N i k ∧
        Selected (view x) s (candidate N i k) ∧ c = hitCost k ∧ ticks = 22+16*(k+1)) ∨
       ((∀ j, j < N → flag (view x).mem (x.r 6) j = 0) ∧ Idle (view x) s ∧
        c = missCost N ∧ ticks = 22+16*N)) := by
  refine ⟨exactObject,decoded,?_⟩
  by_cases ready : ∃ j, j < N ∧ flag (view x).mem (x.r 6) j ≠ 0
  · obtain ⟨k,s,y,lt,first,out,native⟩ := selection e ready
    exact ⟨s,y,_,_,native,by omega,.inl ⟨k,lt,first,out,rfl,rfl⟩⟩
  · have blocked : ∀ j, j < N → flag (view x).mem (x.r 6) j = 0 :=
      fun j lt => Decidable.byContradiction fun nz => ready ⟨j,lt,nz⟩
    obtain ⟨s,y,idle,native,_⟩ := no_ready e blocked
    exact ⟨s,y,_,_,native,Nat.le_refl _,.inr ⟨blocked,idle,rfl,rfl⟩⟩

end FormLang.Sys.KReady.X64
