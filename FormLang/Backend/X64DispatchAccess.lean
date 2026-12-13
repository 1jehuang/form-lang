import FormLang.Backend.X64DispatchWrapper
import FormLang.Architecture.BootCallSite
import FormLang.Architecture.BootStackSafety

/-! Prefix safety for the low dispatcher, including both successors of JZ.
Data operands only. As in BootCallSite the RET operand is checked separately
from the register-only effect of `exec1 .ret`. -/
namespace FormLang.Backend.X64.Dispatch.Access
open Low Architecture Architecture.BootPair Architecture.BootWrapped
open Architecture.BootCallSite

/-- Six save words, the return word (read only), and the body operands. -/
def Target (s : XSt) (a : Nat) (w : Bool) : Prop :=
  (∃ k, k < 6 ∧ a = s.r RSP - 8*(k+1)) ∨
  (w = false ∧ (a = s.r RSP ∨ a = 8*s.r 6)) ∨
  (w = true ∧ (a = 8*s.r 7 ∨ a = 8*s.r 1))

def attempt (t : XSt) : XInstr → Option (Nat × Bool)
  | .ld _ r => some (t.r r,false)
  | .st r _ => some (t.r r,true)
  | .push _ => some (t.r RSP - 8,true)
  | .pop _ | .ret => some (t.r RSP,false)
  | _ => none

/-- Whitelist even non-memory instructions so no unsupported access can
be hidden by the partial projection `attempt`. -/
def Confined (s t : XSt) : XInstr → Prop
  | .push _ => 8 ≤ t.r RSP ∧ Target s (t.r RSP - 8) true
  | .pop _ | .ret => Target s (t.r RSP) false
  | .ld _ r => Target s (t.r r) false
  | .st r _ => Target s (t.r r) true
  | .jz _ | .jmp _ | .test _ | .leaS .. | .movI .. => True
  | _ => False

private def Safe (s : XSt) (start : Int) (u : XSt) : Prop :=
  ∀ pc t k ins, XSteps program start u pc t k → fetchX program pc = some ins →
    Stable s t ∧ Confined s t ins

private theorem advance {s t pc ins} (hf : fetchX program pc = some ins)
    (st : Stable s t) (ok : Confined s t ins)
    (more : ∀ q, next ins pc t = some q → Safe s q (exec1 ins t)) : Safe s pc t := by
  intro _ _ _ _ path fetch
  cases path with
  | refl => rw [hf] at fetch; cases fetch; exact ⟨st,ok⟩
  | step f n rest => rw [hf] at f; cases f; exact more _ n _ _ _ _ rest fetch

private theorem seq {s t pc ins q} (hf : fetchX program pc = some ins)
    (st : Stable s t) (ok : Confined s t ins) (hn : next ins pc t = some q)
    (more : Safe s q (exec1 ins t)) : Safe s pc t :=
  advance hf st ok (by intro p hp; rw [hn] at hp; cases hp; exact more)

private structure Depth (s t : XSt) (n : Nat) : Prop where
  ctx : Stable s t
  sp : t.r RSP = s.r RSP - 8*n

private structure Args (s t : XSt) : Prop where
  cur : t.r 7 = s.r 7
  peer : t.r 6 = s.r 6
  dest : t.r 1 = s.r 1

private theorem save {s t n pc r} (e : WrappedEntry s) (h : Depth s t n) (a : Args s t)
    (hf : fetchX program pc = some (.push r)) (hr : r ≠ RSP) (lt : n < 6)
    (more : ∀ u, Depth s u (n+1) → Args s u → Safe s (pc+1) u) : Safe s pc t := by
  have eq : t.r RSP - 8 = s.r RSP - 8*(n+1) := by rw [h.sp]; omega
  have hit := h.ctx.hit (e.stackHit n lt true)
  rw [← eq] at hit
  obtain ⟨sp,regs,_,ctx⟩ := pushSlot (t := t) hr hit
  have enough := e.stack
  refine seq hf h.ctx ⟨by rw [h.sp]; omega,.inl ⟨n,lt,eq⟩⟩ rfl ?_
  exact more _ ⟨h.ctx.trans ctx,sp.trans eq⟩ ⟨(regs 7 (by decide)).trans a.cur,
    (regs 6 (by decide)).trans a.peer,(regs 1 (by decide)).trans a.dest⟩

private theorem restore {s t n pc r} (e : WrappedEntry s) (h : Depth s t (n+1))
    (hf : fetchX program pc = some (.pop r)) (lt : n < 6)
    (more : ∀ u, Depth s u n → Safe s (pc+1) u) : Safe s pc t := by
  have hit := h.ctx.hit (e.stackHit n lt false)
  rw [← h.sp] at hit
  have tr := translate (m := t.m) (a := t.m.reg RSP) hit
  refine seq hf h.ctx (.inl ⟨n,lt,h.sp⟩) rfl (more _ ⟨h.ctx.trans ?_,?_⟩)
  · simp only [exec1,x86,X86.step,tr]; exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  · have enough := e.stack
    simp only [exec1,set_r,ite_true,h.sp]; omega

private theorem epilogue {s t} (e : WrappedEntry s) (h : Depth s t 6) : Safe s 18 t := by
  refine restore (r := 15) e h rfl (by decide) fun _ h => ?_
  refine restore (r := 14) e h rfl (by decide) fun _ h => ?_
  refine restore (r := 13) e h rfl (by decide) fun _ h => ?_
  refine restore (r := 12) e h rfl (by decide) fun _ h => ?_
  refine restore (r := 5) e h rfl (by decide) fun _ h => ?_
  refine restore (r := 3) e h rfl (by decide) fun _ h => ?_
  exact advance (ins := .ret) rfl h.ctx (.inr (.inl ⟨rfl,.inl (by simpa using h.sp)⟩))
    (by intro q hn; contradiction)

private theorem branches {s t} (e : WrappedEntry s) (h : Depth s t 6)
    (base : t.r 15 = 0) (dest : t.r 1 = s.r 1) : Safe s 12 t := by
  have eq : (exec1 (.leaS 14 15 1) t).r 14 = 8*s.r 1 := by simp [exec1,base,dest]
  have ok : Target s ((exec1 (.leaS 14 15 1) t).r 14) true := .inr (.inr ⟨rfl,.inr eq⟩)
  have post (r) : Depth s (exec1 (.st 14 r) (exec1 (.leaS 14 15 1) t)) 6 := by
    rw [exec1,base,dest,Nat.zero_add,store t r _ (h.ctx.hit e.dest)]
    exact ⟨h.ctx.trans ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,h.sp⟩
  refine advance (ins := .jz 4) rfl h.ctx trivial ?_
  intro q hn
  simp only [next,Option.some.injEq] at hn
  rw [← hn]; split
  · refine seq (ins := .leaS 14 15 1) rfl h.ctx trivial rfl ?_
    exact seq (ins := .st 14 2) rfl (h.ctx.trans ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩) ok rfl (epilogue e (post 2))
  · refine seq (ins := .leaS 14 15 1) rfl (h.ctx.trans ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩) trivial rfl ?_
    refine seq (ins := .st 14 0) rfl (h.ctx.trans ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩) ok rfl ?_
    exact seq (ins := .jmp 3) rfl (post 0).ctx trivial rfl (epilogue e (post 0))

private theorem core {s t} (e : WrappedEntry s) (h : Depth s t 6) (a : Args s t)
    (base : t.r 15 = 0) : Safe s 7 t := by
  refine seq (ins := .leaS 14 15 7) rfl (h.ctx.trans ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩) trivial rfl ?_
  rw [exec1,base,a.cur,Nat.zero_add]
  refine seq (ins := .st 14 2) rfl (h.ctx.trans ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩) (.inr (.inr ⟨rfl,.inl (by simp)⟩)) rfl ?_
  rw [store t 2 _ (h.ctx.hit e.current)]
  let u := put (touch (t.set 14 (8*s.r 7)) (8*s.r 7)) (8*s.r 7) ((t.set 14 (8*s.r 7)).r 2)
  change Safe s 9 u
  refine seq (ins := .leaS 14 15 6) rfl (h.ctx.trans ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩) trivial rfl ?_
  rw [exec1,show u.r 15 = 0 from base,show u.r 6 = s.r 6 from a.peer,Nat.zero_add]
  refine seq (ins := .ld 0 14) rfl (h.ctx.trans ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩) (.inr (.inl ⟨rfl,.inr (by simp)⟩)) rfl ?_
  rw [load u 0 _ (h.ctx.hit e.peer)]
  refine seq (ins := .test 0) rfl (h.ctx.trans ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩) trivial rfl ?_
  exact branches e ⟨h.ctx.trans ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,h.sp⟩ base a.dest

private theorem start {s} (e : WrappedEntry s) : Safe s 0 s := by
  have h : Depth s s 0 := ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl⟩
  refine save (r := 3) e h ⟨rfl,rfl,rfl⟩ rfl (by decide) (by decide) fun _ h a => ?_
  refine save (r := 5) e h a rfl (by decide) (by decide) fun _ h a => ?_
  refine save (r := 12) e h a rfl (by decide) (by decide) fun _ h a => ?_
  refine save (r := 13) e h a rfl (by decide) (by decide) fun _ h a => ?_
  refine save (r := 14) e h a rfl (by decide) (by decide) fun _ h a => ?_
  refine save (r := 15) e h a rfl (by decide) (by decide) fun _ h a => ?_
  refine seq (ins := .movI 15 0) rfl h.ctx trivial rfl ?_
  exact core e ⟨h.ctx.trans ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,h.sp⟩ ⟨a.cur,a.peer,a.dest⟩ rfl

/-- All reachable PCs, without a termination or successful-access premise. -/
theorem prefix_safe {s pc t n ins} (e : WrappedEntry s) (path : XSteps program 0 s pc t n)
    (fetch : fetchX program pc = some ins) : Stable s t ∧ Confined s t ins :=
  start e _ _ _ _ path fetch

theorem every_attempt {s pc t n ins a w} (e : WrappedEntry s)
    (path : XSteps program 0 s pc t n) (fetch : fetchX program pc = some ins)
    (event : attempt t ins = some (a,w)) : Target s a w ∧ Hit t.m a w ∧
      X86.xlate t.m a w = (some a,t.m.tlb,0,t.m.mem) := by
  obtain ⟨ctx,ok⟩ := prefix_safe e path fetch
  have target : Target s a w := by
    cases ins <;> simp only [attempt,Option.some.injEq,Prod.mk.injEq] at event <;> try contradiction
    all_goals obtain ⟨rfl,rfl⟩ := event
    case push => exact ok.2
    all_goals exact ok
  suffices hit : Hit s.m a w from ⟨target,ctx.hit hit,translate (ctx.hit hit)⟩
  rcases target with ⟨j,lt,rfl⟩ | ⟨rfl,rfl|rfl⟩ | ⟨rfl,rfl|rfl⟩
  · exact e.stackHit j lt w
  · exact e.returnHit
  · exact e.peer
  · exact e.current
  · exact e.dest

/-- Whole-service envelope: CALL also writes the return word and the
caller reloads the result. Only the selected job's token is writable. -/
def Allowed (i : Bool) (a : Nat) (w : Bool) : Prop :=
  (stack i - 48 ≤ a ∧ a + 8 ≤ BootInterrupt.frame i) ∨ a = 8*result ∨
    (w = true ∧ a = token i) ∨ (w = false ∧ a = token (!i))

open Sys.KBootPages (Tenant root privateByte)

/-- Physical safety of each byte, not only the base of the quadword. -/
structure Protected (i : Bool) (p : Nat) (w : Bool) : Prop where
  low : p < 0x200000
  tables : ∀ t, p < root t * 4096 ∨ (root t + 4)*4096 ≤ p
  payload : ∀ t, ¬ privateByte t p
  frames : ∀ j, p < BootInterrupt.frame j ∨ BootInterrupt.frame j + 176 ≤ p
  peer : w = true → p < token (!i) ∨ token (!i) + 16384 ≤ p

private theorem interval {i p w l u} (lo : l ≤ p) (hi : p < u)
    (low : u ≤ 0x200000)
    (pages : ∀ t, u ≤ root t * 4096 ∨ (root t + 6)*4096 ≤ l)
    (frames : ∀ j, u ≤ BootInterrupt.frame j ∨ BootInterrupt.frame j + 176 ≤ l)
    (peer : w = true → u ≤ token (!i) ∨ token (!i) + 16384 ≤ l) : Protected i p w := by
  constructor
  · omega
  · intro t; have := pages t; omega
  · intro t; have := pages t; unfold privateByte; omega
  · intro j; have := frames j; omega
  · intro hw; have := peer hw; omega

private theorem protect {i a w} (ok : Allowed i a w) {p} (lo : a ≤ p) (hi : p < a+8) :
    Protected i p w := by
  rcases ok with st | rfl | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  all_goals first
    | refine interval (Nat.le_trans st.1 lo) (Nat.lt_of_lt_of_le hi st.2) ?_ ?_ ?_ ?_
    | refine interval lo hi ?_ ?_ ?_ ?_
  all_goals first
    | (intro eq; contradiction)
    | (intro t; cases t <;> cases i <;> decide)
    | (intro _; cases i <;> decide)
    | (cases i <;> decide)

/-- The admitted image's user walks cannot reach any of these bytes. -/
theorem Protected.no_user_walk {b : ByteArray} (cert : PairedImage.accept b = true)
    {i p w} (h : Protected i p w) (t : Tenant) (op v) :
    ¬ Sys.KBootPages.Walk b (Sys.KBootPages.jobCR3 b t / 4096) op v p := by
  have admitted := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp cert).1).1
  have check := (Bool.and_eq_true_iff.mp admitted).1
  simp only [Sys.KBootPages.accept,Bool.and_eq_true,List.all_eq_true,beq_iff_eq] at admitted
  rw [admitted.2 t (by cases t <;> simp), Nat.mul_div_cancel _ (by decide)]
  intro walk
  rcases Sys.KBootPages.confinement check t op v _ walk with code | data
  · exact Nat.not_le.mpr h.low code.1
  · exact h.payload t data.1

def Physical (i : Bool) (m : X86.MSt) (a : Nat) (w : Bool) : Prop :=
  Allowed i a w ∧ a % 8 = 0 ∧ ∀ d, d < 8 → Protected i (a+d) w ∧
    X86.xlate m (a+d) w = (some (a+d),m.tlb,0,m.mem)

private theorem physical {i m a w} (ok : Allowed i a w) (align : a % 8 = 0)
    (hit : Hit m a w) : Physical i m a w := by
  refine ⟨ok,align,?_⟩
  intro d hd
  have safe := protect ok (p := a+d) (by omega) (by omega)
  refine ⟨safe,translate (BootInterrupt.same_page hit ?_ ?_)⟩
  · exact Nat.lt_trans safe.low (by decide)
  · unfold X86.vpn; omega

/-- Specialize the wrapper to the actual ABI after the SERVICE call. -/
theorem service_attempt {x i keep pc t n ins a w} (h : Ready x i keep)
    (path : XSteps program 0 (issue service x) pc t n) (fetch : fetchX program pc = some ins)
    (event : attempt t ins = some (a,w)) : Physical i t.m a w := by
  obtain ⟨args,e,_⟩ := prepare h
  obtain ⟨_,sp,_⟩ := issued h
  obtain ⟨target,hit,_⟩ := every_attempt e path fetch event
  have cur : (issue service x).r 7 = slot i := args.1
  have peer : (issue service x).r 6 = slot (!i) := args.2.1
  have dest : (issue service x).r 1 = result := args.2.2.2
  have aligned : stack i % 8 = 0 := by cases i <;> decide
  have tok (j) : 8*slot j = token j := by cases j <;> decide
  simp only [Target,sp,cur,peer,dest,tok] at target
  have boundary := (BootStackSafety.layout i).2.2.2.1
  apply physical _ _ hit
  · rcases target with ⟨k,lt,eq⟩ | ⟨hw,eq|eq⟩ | ⟨hw,eq|eq⟩
    · exact .inl (by omega)
    · exact .inl (by omega)
    · exact .inr (.inr (.inr ⟨hw,eq⟩))
    · exact .inr (.inr (.inl ⟨hw,eq⟩))
    · exact .inr (.inl eq)
  · rcases target with ⟨k,lt,eq⟩ | ⟨_,eq|eq⟩ | ⟨_,eq|eq⟩ <;> rw [eq]
    · omega
    · exact aligned
    · cases i <;> decide
    · cases i <;> decide
    · decide

/-- Bind prefix safety to the admitted bytes and a terminating execution.
Include the implicit CALL store before entry and the caller's load after RET.
The execution still assumes `Ready`, sequential instruction fetch and no
asynchronous re-entry. `Physical` concerns the data path, not fetch traffic. -/
theorem execute {b : ByteArray} (cert : PairedImage.accept b = true)
    {x i keep} (h : Ready x i keep) :
    decode (b.extract 0x1310 0x1337) = some service ∧
    b.extract (service.callee - 0x100000 + 0x1000)
      (0x1640 + expected.length) = ⟨expected.toArray⟩ ∧
    let u := arguments service x
    let s := issue service x
    Physical i u.m (u.r RSP - 8) true ∧
    (∀ pc t n ins, XSteps program 0 s pc t n → fetchX program pc = some ins →
      Confined s t ins ∧ ∀ a w, attempt t ins = some (a,w) → Physical i t.m a w) ∧
    ∃ z, XSteps program 0 s 24 z (7 + ticks (s.m.mem (8*s.r 6)) + 6) ∧
      fetchX program 24 = some .ret ∧ z.m.mem (z.r RSP) = service.returnPC ∧
      Physical i z.m (z.r RSP) false ∧
      Physical i (exec1 .ret z).m service.reload false := by
  obtain ⟨site,fn⟩ := linked cert
  obtain ⟨_,e,sv,ra,_,read⟩ := prepare h
  refine ⟨site,fn,?_,?_,?_⟩
  · change Physical i (arguments service x).m (x.r RSP - 8) true
    rw [h.sp,Nat.add_sub_cancel]
    exact physical (.inl ⟨Nat.sub_le _ _,Nat.le_refl _⟩) (by cases i <;> decide) (h.page true)
  · intro pc t n ins path fetch
    exact ⟨(prefix_safe e path fetch).2,fun _ _ event => service_attempt h path fetch event⟩
  · obtain ⟨z,path,stop,_,_,ret,_,_,hits⟩ := wrapped e _ sv
    exact ⟨z,path,stop,ret.trans ra,service_attempt h path stop rfl,
      physical (.inr (.inl rfl)) (by decide) (hits _ _ read)⟩

end FormLang.Backend.X64.Dispatch.Access
