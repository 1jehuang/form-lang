import FormLang.Architecture.BootImageEntry
import FormLang.Backend.X64Trap

/-! SERVICE interrupt-to-call slice. Start at the normalized interrupt label
with vector, error and hardware words present. PUSH uses native X86.step.
Comparisons use identity-mapped supervisor words. EOI is an external event,
not a model of the interrupt controller. No asynchronous re-entry. -/
namespace FormLang.Architecture.BootInterrupt
open Backend.X64 Backend.X64.Dispatch BootPair BootWrapped

abbrev regs := Backend.X64Trap.bootRegs.map Backend.X64Trap.Reg.num

theorem saved_bytes {b : ByteArray} (cert : PairedImage.accept b = true) :
    let bytes := (b.extract 0x1223 0x1310).extract 35 58
    encodeAll (regs.map .push) = .ok bytes ∧
    bytes.data.toList = Backend.X64Trap.bytes (Backend.X64Trap.save Backend.X64Trap.bootRegs) := by
  rw [PairedImage.interrupt_site cert]
  rw [show PairedImage.interruptBytes.extract 35 58 = (⟨(Backend.X64Trap.bytes (Backend.X64Trap.save Backend.X64Trap.bootRegs)).toArray⟩ : ByteArray) by decide +kernel]
  constructor <;> rfl

def current := 0x101128
def frame (i : Bool) := stack i + 8

def cld (x : XSt) := {x with df := false}
def save (x : XSt) := execL (regs.map .push) (cld x)

/-- For identity hits, a second address within the same page inherits the
permission and physical page, even at a different word offset. -/
theorem same_page {m a w} (h : Low.Hit m a w) {b : Nat} (low : b < X86.KBASE)
    (eq : X86.vpn b = X86.vpn a) : Low.Hit m b w := by
  obtain ⟨_,f,look,d,allowed,pa⟩ := h
  refine ⟨low,f,by rw [eq]; exact look,d,allowed,?_⟩
  unfold X86.vpn at eq; omega

structure Context (x : XSt) (i : Bool) : Prop where
  stackPage : ∀ w, Low.Hit x.m (stack i) w
  jobs : ∀ j w, Low.Hit x.m (8*slot j) w
  resultPage : ∀ w, Low.Hit x.m (8*result) w

structure Incoming (x : XSt) (i : Bool) : Prop extends Context x i where
  sp : x.r RSP = frame i + 120
  cs : x.m.mem (x.r RSP + 24) = 0x23
  active : x.m.mem current = token i
  cr3 : x.m.mem (token i + 8) = x.m.cr3
  peer : x.m.mem (token i + 16) = token (!i)

structure Saved (x y : XSt) (i : Bool) : Prop extends Context y i where
  sp : y.r RSP = frame i
  df : y.df = false
  active : y.m.mem current = token i
  cr3 : y.m.mem (token i + 8) = y.m.cr3
  peer : y.m.mem (token i + 16) = token (!i)
  slots : ∀ j, y.m.mem (8*slot j) = x.m.mem (8*slot j)
  fields : ∀ d, y.m.mem (frame i + 120 + d) = x.m.mem (x.r RSP + d)
  budget : y.m.mem (token i + 40) = x.m.mem (token i + 40)
  pushed : ∀ k (hk : k < regs.length), y.m.mem (frame i + 120 - 8*(k+1)) = x.r regs[k]

private theorem distances (i : Bool) : 120 ≤ frame i + 120 ∧
    current < frame i ∧ token i + 40 < frame i ∧
    (∀ j, 8*slot j < frame i ∨ frame i+120 ≤ 8*slot j) ∧
    frame i+120 < X86.KBASE ∧ frame i / 4096 = stack i / 4096 ∧
    (frame i + 120) / 4096 = stack i / 4096 := by
  cases i <;> decide

theorem save_correct {x : XSt} {i : Bool} (h : Incoming x i) : Saved x (save x) i := by
  obtain ⟨enough,cur,job,slots,lo,base,top⟩ := distances i
  have sp : (cld x).r RSP = frame i + 120 := h.sp
  have hits (k) (hk : k < regs.length) : Low.Hit (cld x).m ((cld x).r RSP - 8*(k+1)) true := by
    rw [sp]; change k < 15 at hk
    apply same_page (h.stackPage true) (by omega)
    unfold X86.vpn; omega
  have bound : 8*regs.length ≤ (cld x).r RSP := by rw [sp]; exact enough
  have pr := Low.pushes regs (cld x) (by decide) bound hits
  have df := execL_df (regs.map .push) (cld x)
  unfold save
  generalize execL (regs.map .push) (cld x) = y at pr df ⊢
  obtain ⟨reg,stored,rest,ctx⟩ := pr
  have len : 8*regs.length = 120 := rfl
  rw [sp] at stored
  simp only [sp,len,Nat.add_sub_cancel] at rest reg
  refine ⟨⟨fun w => ctx.hit (h.stackPage w),fun j w => ctx.hit (h.jobs j w),
    fun w => ctx.hit (h.resultPage w)⟩,reg RSP,df,?_,?_,?_,?_,?_,?_,stored⟩
  · exact (rest current (.inl cur)).trans h.active
  · rw [rest _ (by omega),ctx.cr3]; exact h.cr3
  · exact (rest _ (by omega)).trans h.peer
  · exact fun j => rest _ (slots j)
  · intro d; rw [h.sp]; exact rest _ (by omega)
  · exact rest _ (.inl job)

/-- The validation comparisons are unsigned. The stack interval is closed,
whereas the end of the code page is excluded. -/
def valid (ss sp ip : Nat) : Bool :=
  ss == 0x1b && 0x204000 ≤ sp && sp ≤ 0x205000 && 0x200000 ≤ ip && ip < 0x201000

def continuation (m : Nat → Nat) (sp : Nat) :=
  valid (m (sp+168)) (m (sp+160)) (m (sp+136))

/-- DECQ is modular, including on a corrupted zero budget. -/
def dec (q : Nat) := (q + (W64-1)) % W64

def keep (vector budget : Nat) (ok : Bool) :=
  (vector == 128 || (vector == 32 && dec budget != 0)) && ok

theorem timer {n : Nat} (pos : 0 < n) (bound : n < W64) (ok : Bool) :
    dec n = n-1 ∧ keep 32 n ok = (decide (1 < n) && ok) := by
  have sub : dec n = n-1 := by
    unfold dec
    rw [show n + (W64-1) = n-1+W64 by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  refine ⟨sub,?_⟩
  by_cases eq : n = 1
  · subst n; simp [keep,sub]
  · simp [keep,sub,show n-1 ≠ 0 by omega,show 1 < n by omega]

/-- Calls to trace and end_service are separate boundaries. They may change
unrelated data. The preserved words are those used to decide dispatch or
needed by the two-slot interference proof. -/
structure Hook where
  run : XSt → XSt
  sp : ∀ y, (run y).r RSP = y.r RSP
  job : ∀ y, (run y).r 3 = y.r 3
  df : ∀ y, (run y).df = y.df
  stable : ∀ y, Low.Stable y (run y)
  slots : ∀ y j, (run y).m.mem (8*slot j) = y.m.mem (8*slot j)
  peer : ∀ y, (run y).m.mem (y.r 3+16) = y.m.mem (y.r 3+16)
  fields : ∀ y d, d ∈ [120,136,160,168] → (run y).m.mem (y.r RSP+d) = y.m.mem (y.r RSP+d)

/-- In this projection the controller acknowledgement is observable in the
route. OUT has no effect on the protected data or registers used below. -/
inductive Route where | timer | synchronous deriving DecidableEq

def route (y : XSt) := if y.m.mem (y.r RSP+120) = 32 then Route.timer else .synchronous

def charge (x : XSt) :=
  if x.m.mem (x.r RSP+120) = 32 then
    x.setM (x.r 3+40) (dec (x.m.mem (x.r 3+40))) else x

def classify (y : XSt) : XSt :=
  let vector := y.m.mem (y.r RSP+120)
  let ok := keep vector (y.m.mem (y.r 3+40)) (continuation y.m.mem (y.r RSP))
  (((charge y).set 7 (y.r 3)).set 6 (y.m.mem (y.r 3+16))).set 2 (if ok then y.r 3 else 0)

def finish (service : Hook) (z : XSt) :=
  if z.r 2 = 0 then
    let t := service.run z
    ((t.set 7 (t.r 3)).set 6 (t.m.mem (t.r 3+16))).set 2 0
  else z

def handler (trace service : Hook) (x : XSt) : Option XSt := do
  guard (x.m.mem (x.r RSP+24) == 0x23)
  let y := save x
  let a := y.set 3 (y.m.mem current)
  guard (a.r RSP == a.r 3 + 0x3f50)
  guard (a.m.cr3 == a.m.mem (a.r 3+8))
  let z := if route a = .timer then a else trace.run a
  return finish service (classify z)

structure Boundary (x : XSt) (i : Bool) : Prop extends Context x i where
  sp : x.r RSP = frame i
  df : x.df = false
  job : x.r 3 = token i
  peer : x.m.mem (x.r 3+16) = token (!i)

private theorem Hook.boundary (f : Hook) {x : XSt} {i : Bool} (h : Boundary x i) :
    Boundary (f.run x) i := by
  have s := f.stable x
  refine ⟨⟨fun w => s.hit (h.stackPage w),fun j w => s.hit (h.jobs j w),
    fun w => s.hit (h.resultPage w)⟩,(f.sp _).trans h.sp,(f.df _).trans h.df,
    (f.job _).trans h.job,?_⟩
  rw [f.job,f.peer,h.peer]

private theorem classify_ready {x : XSt} {i : Bool} (h : Boundary x i) :
    let k := keep (x.m.mem (x.r RSP+120)) (x.m.mem (x.r 3+40)) (continuation x.m.mem (x.r RSP))
    Boundary (classify x) i ∧ BootCallSite.Ready (classify x) i k ∧
    ∀ j, (classify x).m.mem (8*slot j) = x.m.mem (8*slot j) := by
  intro k
  have val : (if k then x.r 3 else 0) = resume i k := by rw [h.job]; rfl
  have ne (j) : 8*slot j ≠ x.r 3+40 := by rw [h.job]; cases j <;> cases i <;> decide
  unfold classify charge
  dsimp only
  split
  · refine ⟨⟨⟨h.stackPage,h.jobs,h.resultPage⟩,h.sp,h.df,h.job,?_⟩,
      ⟨h.job,h.peer,val,h.sp,h.df,h.stackPage,h.jobs _ _,h.jobs _ _,h.resultPage⟩,?_⟩
    · exact (ite_eq_right (show x.r 3+16 ≠ x.r 3+40 by omega)).trans h.peer
    · exact fun j => ite_eq_right (ne j)
  · exact ⟨⟨⟨h.stackPage,h.jobs,h.resultPage⟩,h.sp,h.df,h.job,h.peer⟩,
      ⟨h.job,h.peer,val,h.sp,h.df,h.stackPage,h.jobs _ _,h.jobs _ _,h.resultPage⟩,fun _ => rfl⟩

private theorem finish_ready {z : XSt} {i k : Bool} (f : Hook)
    (h : Boundary z i) (args : BootCallSite.Ready z i k) :
    BootCallSite.Ready (finish f z) i k ∧ ∀ j, (finish f z).m.mem (8*slot j) = z.m.mem (8*slot j) := by
  unfold finish
  split
  · next off =>
    have no : k = false := by
      have p := args.tokenArg.symm.trans off
      cases k <;> cases i <;> simp [resume,token] at *
    subst k
    have r := f.boundary h
    exact ⟨⟨r.job,r.peer,rfl,r.sp,r.df,r.stackPage,r.jobs _ _,r.jobs _ _,r.resultPage⟩,f.slots z⟩
  · exact ⟨args,fun _ => rfl⟩

def decision (x : XSt) (i : Bool) :=
  keep (x.m.mem (x.r RSP)) (x.m.mem (token i + 40))
    (valid (x.m.mem (x.r RSP+48)) (x.m.mem (x.r RSP+40)) (x.m.mem (x.r RSP+16)))

private theorem classify_saved {x y : XSt} {i : Bool} (h : Saved x y i) (trace : Hook) :
    let a := y.set 3 (y.m.mem current)
    let z := if route a = .timer then a else trace.run a
    Boundary z i ∧
    keep (z.m.mem (z.r RSP+120)) (z.m.mem (z.r 3+40)) (continuation z.m.mem (z.r RSP)) = decision x i ∧
    ∀ j, z.m.mem (8*slot j) = x.m.mem (8*slot j) := by
  intro a z
  have arg : a.r 3 = token i := h.active
  have base : Boundary a i := by
    refine ⟨⟨h.stackPage,h.jobs,h.resultPage⟩,h.sp,h.df,arg,?_⟩
    rw [arg]; exact h.peer
  have vector : a.m.mem (a.r RSP+120) = x.m.mem (x.r RSP) := by
    rw [base.sp]; exact h.fields 0
  have budget : a.m.mem (a.r 3+40) = x.m.mem (token i + 40) := by rw [arg]; exact h.budget
  have ok : continuation a.m.mem (a.r RSP) =
      valid (x.m.mem (x.r RSP+48)) (x.m.mem (x.r RSP+40)) (x.m.mem (x.r RSP+16)) := by
    unfold continuation
    rw [base.sp]
    rw [show a.m.mem (frame i+168) = _ from h.fields 48,
      show a.m.mem (frame i+160) = _ from h.fields 40,
      show a.m.mem (frame i+136) = _ from h.fields 16]
  unfold z
  split
  · exact ⟨base,by rw [vector,budget,ok]; rfl,h.slots⟩
  · next sync =>
    have ne : x.m.mem (x.r RSP) ≠ 32 := by
      intro bad; apply sync; unfold route; rw [vector,bad]; rfl
    refine ⟨trace.boundary base,?_,fun j => (trace.slots _ j).trans (h.slots j)⟩
    rw [trace.sp,trace.fields _ _ (by decide),vector]
    unfold continuation
    rw [trace.fields _ _ (by decide),trace.fields _ _ (by decide),trace.fields _ _ (by decide)]
    unfold continuation at ok
    rw [ok]; simp [decision,keep,show (x.m.mem (x.r RSP) == 32) = false from beq_eq_false_iff_ne.mpr ne]

/-- Native save and both paths through the SERVICE classifier establish all
ABI obligations and preserve both live slots, including on retirement. -/
theorem to_call {x : XSt} {i : Bool} (entry : Incoming x i) (trace service : Hook) :
    ∃ u, handler trace service x = some u ∧ BootCallSite.Ready u i (decision x i) ∧
      ∀ j, u.m.mem (8*slot j) = x.m.mem (8*slot j) := by
  have good := save_correct entry
  unfold handler
  simp only [entry.cs,beq_self_eq_true]
  generalize save x = y at good ⊢
  have top : frame i = token i + 0x3f50 := by cases i <;> decide
  have rsp : (y.set 3 (y.m.mem current)).r RSP = (y.set 3 (y.m.mem current)).r 3 + 0x3f50 :=
    good.sp.trans (top.trans (congrArg (· + 0x3f50) good.active.symm))
  have cr : (y.set 3 (y.m.mem current)).m.cr3 =
      (y.set 3 (y.m.mem current)).m.mem ((y.set 3 (y.m.mem current)).r 3 + 8) := by
    change y.m.cr3 = y.m.mem (y.m.mem current + 8)
    rw [good.active,good.cr3]
  obtain ⟨boundary,eq,slots⟩ := classify_saved good trace
  obtain ⟨h,args,mem⟩ := classify_ready boundary
  rw [eq] at args
  obtain ⟨last,rest⟩ := finish_ready service h args
  exact ⟨_,by simp only [rsp,cr,beq_self_eq_true]; rfl,
    last,fun j => (rest j).trans ((mem j).trans (slots j))⟩

/-- The handler cannot dispatch kernel exceptions or use the wrong job
stack or address space, regardless of the hook implementations. -/
theorem guards {x u : XSt} {trace service : Hook} (ok : handler trace service x = some u) :
    x.m.mem (x.r RSP+24) = 0x23 ∧
    (save x).r RSP = (save x).m.mem current + 0x3f50 ∧
    (save x).m.cr3 = (save x).m.mem ((save x).m.mem current + 8) := by
  unfold handler at ok
  generalize save x = y at ok ⊢
  simp [guard, RSP] at ok
  split at ok
  · simp only [Option.bind_some] at ok
    split at ok
    · simp only [Option.bind_some] at ok
      split at ok
      · rename_i cs sp cr; exact ⟨cs,sp,cr⟩
      · cases ok
    · cases ok
  · cases ok

/-- CALL itself writes only the return slot. Thus neither the save sequence,
the hooks, classification nor CALL can change the ownership tokens. -/
theorem issue_frame {x : XSt} {i : Bool} (entry : Incoming x i) (trace service : Hook) :
    ∃ u, handler trace service x = some u ∧
      let s := BootCallSite.issue BootCallSite.service u
      abi (Low.view s) i (decision x i) ∧ Low.WrappedEntry s ∧
      Hardware.SysVLeaf.entry (proj s (UInt64.ofNat BootCallSite.service.callee)) ∧
      ∀ j, (Low.view s).mem (slot j) = (Low.view x).mem (slot j) := by
  obtain ⟨u,call,ready,frame⟩ := to_call entry trace service
  obtain ⟨args,en,sv,_,mem,_⟩ := BootCallSite.prepare ready
  refine ⟨u,call,args,en,sv,?_⟩
  intro j
  have ne : 8*slot j ≠ stack i := by cases j <;> cases i <;> decide
  change (BootCallSite.issue BootCallSite.service u).m.mem (8*slot j) = _
  rw [mem, X86.upd,ite_eq_right ne,frame]; rfl

/-- A supplied normalized interrupt reaches the admitted wrapper and selects
the peer or validated continuation, using the pre-save peer word. -/
theorem dispatch {b : ByteArray} (cert : PairedImage.accept b = true) {x : XSt} {i : Bool}
    (entry : Incoming x i) (trace service : Hook) :
    let selected := BootDispatch.pick (resume i (decision x i)) (x.m.mem (8*slot (!i)))
    ∃ u z, handler trace service x = some u ∧
      let c := BootCallSite.service
      let s := BootCallSite.issue c u
      XSteps program 0 s 24 z (7 + ticks (x.m.mem (8*slot (!i))) + 6) ∧
      z.m.mem (z.r RSP) = c.returnPC ∧
      (BootCallSite.reload c z).r 0 = selected ∧
      BootCallSite.nextPC c z = if selected = 0 then c.donePC else c.resumePC := by
  intro selected
  obtain ⟨u,call,ready,slots⟩ := to_call entry trace service
  obtain ⟨c,site,_,args,z,run,_,ra,_,reload,pc,res⟩ := BootCallSite.execute cert ready
  have eq := Option.some.inj (site.symm.trans (BootCallSite.linked cert).1)
  subst c
  rw [slots] at res
  have ptr : (BootCallSite.issue BootCallSite.service u).r 6 = slot (!i) := args.2.1
  have mem := (BootCallSite.prepare ready).2.2.2.2.1
  have ne : 8*slot (!i) ≠ stack i := by cases i <;> decide
  rw [ptr,mem,X86.upd,ite_eq_right ne,slots] at run
  rw [res] at pc
  exact ⟨u,z,call,run,ra,reload.trans res,pc⟩

/-- The identity-hit assumptions cover all direct supervisor operands used
by the projected guards, metadata updates and save sequence. Hook internals
are deliberately not included. -/
theorem operand_hits {x : XSt} {i : Bool} (h : Incoming x i) :
    Low.Hit x.m current false ∧
    (∀ w d, d ≤ 40 → Low.Hit x.m (token i+d) w) ∧
    (∀ w d, d ≤ 168 → Low.Hit x.m (frame i+d) w) := by
  refine ⟨same_page (h.resultPage false) (by decide) (by decide),?_,?_⟩
  · intro w d hd
    apply same_page (h.jobs i w)
    · cases i <;> simp [token,X86.KBASE] <;> omega
    · cases i <;> simp [token,X86.vpn,slot] <;> omega
  · intro w d hd
    apply same_page (h.stackPage w)
    · have lo : frame i + 168 < X86.KBASE := by cases i <;> decide
      omega
    · have eq : (frame i + 168) / 4096 = stack i / 4096 := by cases i <;> decide
      unfold X86.vpn frame at *; omega

/-- External user interrupt delivery, after the stub has normalized vector
and error words. The hardware-provided CS is the paired ring-3 selector.
No restriction on saved user SS, SP, IP or original GPRs. -/
structure Trap where
  vector : Nat
  error : Nat
  ip : Nat
  flags : Nat
  sp : Nat
  ss : Nat
  regs : Nat → Nat
  df : Bool

def install (s : XSt) (i : Bool) (t : Trap) : XSt :=
  let p := frame i + 120
  let m := fun a => if a = current then token i else
    if a = p then t.vector else if a = p+8 then t.error else
    if a = p+16 then t.ip else if a = p+24 then 0x23 else
    if a = p+32 then t.flags else if a = p+40 then t.sp else
    if a = p+48 then t.ss else s.m.mem a
  {s with df := t.df, m := {s.m with mem := m, reg := X86.upd t.regs RSP p}}

private theorem installed {s : XSt} (ctx : Context s false)
    (root : s.m.mem (token false+8) = s.m.cr3)
    (peer : s.m.mem (token false+16) = token true) (t : Trap) :
    Incoming (install s false t) false ∧
    (∀ j, (install s false t).m.mem (8*slot j) = s.m.mem (8*slot j)) ∧
    decision (install s false t) false =
      keep t.vector (s.m.mem (token false+40)) (valid t.ss t.sp t.ip) := by
  have off : frame false = 0x10cf50 := by decide
  refine ⟨⟨⟨ctx.stackPage,ctx.jobs,ctx.resultPage⟩,rfl,?_,rfl,?_,?_⟩,?_,?_⟩
  · simp [install,XSt.r,X86.upd,current,off,token]
  · have unchanged : (install s false t).m.mem (token false+8) = s.m.mem (token false+8) := by
      simp [install,current,off,token]
    exact unchanged.trans root
  · have unchanged : (install s false t).m.mem (token false+16) = s.m.mem (token false+16) := by
      simp [install,current,off,token]
    exact unchanged.trans peer
  · intro j; cases j <;> simp [install,current,off,token,slot]
  · simp [decision,install,XSt.r,X86.upd,current,off,token]

private theorem first_from {s : XSt} (init : Concurrent.Init system (Low.view s))
    (tr : BootNativeExecution.Translation s) (pages : ∀ i w, Low.Hit s.m (stack i) w)
    (root : s.m.mem (token false+8) = s.m.cr3)
    (peer : s.m.mem (token false+16) = token true) (read : Low.Hit s.m (8*result) false)
    (t : Trap)
    (trace service : Hook) :
    let x := install s false t
    let k := keep t.vector (s.m.mem (token false+40)) (valid t.ss t.sp t.ip)
    ∃ u, handler trace service x = some u ∧
      let a := BootCallSite.issue BootCallSite.service u
      abi (Low.view a) false k ∧ Low.WrappedEntry a ∧
      Hardware.SysVLeaf.entry (proj a (UInt64.ofNat BootCallSite.service.callee)) ∧
      ∀ j, (Low.view a).mem (slot j) = token j := by
  have ctx : Context s false := ⟨pages false,tr.slots,fun w => by cases w; exact read; exact tr.dest⟩
  obtain ⟨h,slots,eq⟩ := installed ctx root peer t
  obtain ⟨u,ok,args,en,sv,mem⟩ := issue_frame h trace service
  rw [eq] at args
  exact ⟨u,ok,args,en,sv,fun j => (mem j).trans ((slots j).trans (init j))⟩

/-- For the first job the checking obligations come from the accepted ELF
and chosen initial translation policy, not a supplied `Incoming` witness. -/
theorem first {b : ByteArray} (cert : PairedImage.accept b = true) (t : Trap)
    (trace service : Hook) :
    let s := BootImageEntry.prepare b
    let x := install s false t
    let k := keep t.vector (s.m.mem (token false+40)) (valid t.ss t.sp t.ip)
    ∃ u, handler trace service x = some u ∧
      let a := BootCallSite.issue BootCallSite.service u
      abi (Low.view a) false k ∧ Low.WrappedEntry a ∧
      Hardware.SysVLeaf.entry (proj a (UInt64.ofNat BootCallSite.service.callee)) ∧
      ∀ j, (Low.view a).mem (slot j) = token j := by
  obtain ⟨init,tr,pages⟩ := BootImageEntry.admitted cert
  obtain ⟨root,peer,read⟩ := BootImageEntry.metadata cert
  exact first_from init tr pages root peer read t trace service

end FormLang.Architecture.BootInterrupt
