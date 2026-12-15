import FormLang.Architecture.ServiceResidentResetScan

/-! Concrete low-address reset call from the controller. RSP here is the
post-guest RSP (not the return slot of either invocation). The argument
word is loaded from the caller's spill, not taken from any guest register.
Use the backend CALL push and the real `XSteps` of `Scrub.reset`. RET is
terminal in XSteps. Its translated load and target are separate obligations.
Assume successful sequential instruction fetch, no asynchronous changes,
and, at this layer only, warm identity data translations. -/
namespace FormLang.Architecture.ServiceResidentReset
open Backend.X64 Backend.X64.Scrub
open Scrub.Low (RangeCall RangeResult range_at byte)
open Dispatch.Low (Hit Stable touch put translate view)

structure Stack (x : XSt) : Prop where
  lo : 0x117020 + 56 ≤ x.r RSP
  hi : x.r RSP + 48 ≤ 0x11b020
  align : x.r RSP % 16 = 0

structure Warm (x : XSt) : Prop where
  stack : ∀ a, x.r RSP-56 ≤ a → a < x.r RSP+48 → ∀ w, Hit x.m a w
  data : ∀ a, 0x11b900 ≤ a → a < 0x11c100 → ∀ w, Hit x.m a w

/-- The callee does not depend on the initial scan index. -/
structure CallReady (x : XSt) : Prop extends Stack x, Warm x where
  pointer : x.m.mem (x.r RSP + 24) = 0x11b900/8

structure Ready (x : XSt) : Prop extends CallReady x where
  index : x.m.mem (x.r RSP + 40) = 0

/-- Spills are disjoint from the 7-word CALL/save interval. In particular
[sp,sp+8) is untouched. The entire staging range is supervisor-only. -/
def Written (sp a : Nat) : Prop := (sp-56 ≤ a ∧ a < sp) ∨
  (sp+8 ≤ a ∧ a < sp+24) ∨ (0x11b900 ≤ a ∧ a < 0x11c100)

variable {x w : XSt}

theorem Stack.ranges (s : Stack x) (a : Nat) (h : Written (x.r RSP) a) :
    ServiceResidentPages.supervisor a ∧ a < 2^21 ∧
    ((0x117020 ≤ a ∧ a < 0x11b020) ∨ (0x11b900 ≤ a ∧ a < 0x11c100)) := by
  have := s.lo
  have := s.hi
  unfold Written at h
  unfold ServiceResidentPages.supervisor
  omega

theorem Warm.translation (h : Warm x) (a : Nat) (wa : Written (x.r RSP) a) (wr : Bool) :
    X86.xlate x.m a wr = (some a,x.m.tlb,0,x.m.mem) := by
  rcases wa with s | s | d
  · exact translate (h.stack a s.1 (by omega) wr)
  · exact translate (h.stack a (by omega) (by omega) wr)
  · exact translate (h.data a d.1 d.2 wr)

/-- The effective addresses of the two stack stores are computed before
entering the callee. Move projections include the data and PSC touches. -/
def args (c : Operands) (x : XSt) :=
  let sp := x.r RSP
  let p := sp + c.pointer
  let t := ((touch x p).set 7 (x.m.mem p)).set 6 c.count
  let u := put (touch t (sp+c.saveAX)) (sp+c.saveAX) (t.r 0)
  put (touch u (sp+c.saveDX)) (sp+c.saveDX) (u.r 2)

def enter (x : XSt) := BootCallSite.call (args site x) 0x11e72c

/-- Materialize an effective address temporarily in R14 for the backend's
register-indirect loads/stores. Restore R14 after each store. These are
semantic projections, not extra retired instructions. -/
def storeQ (x : XSt) (a r : Nat) :=
  (exec1 (.st 14 r) (x.set 14 a)).set 14 (x.r 14)

private theorem store_eq (x : XSt) (a r : Nat) (ne : r ≠ 14) (hit : Hit x.m a true) :
    storeQ x a r = put (touch x a) a (x.r r) := by
  rw [storeQ,Dispatch.Low.store x r a hit,set_r,ite_eq_right ne]
  have eq : X86.upd (X86.upd x.m.reg 14 a) 14 (x.r 14) = x.m.reg := by
    funext k
    by_cases h : k = 14 <;> simp [X86.upd,XSt.r,h]
  simp only [put,touch,XSt.set,eq]
  rfl

theorem load_eq (x : XSt) (a r : Nat) (hit : Hit x.m a false) :
    exec1 (.ld r r) (x.set r a) = (touch x a).set r (x.m.mem a) := by
  have tr := translate (m := (x.set r a).m) (a := a) (w := false) hit
  have addr : (x.set r a).m.reg r = a := ite_eq_left rfl
  have eq : X86.upd (X86.upd x.m.reg r a) r (x.m.mem a) = X86.upd x.m.reg r (x.m.mem a) := by
    funext k
    by_cases h : k = r <;> simp [X86.upd,h]
  simp only [exec1,x86,X86.step,addr,tr]
  simp only [touch,XSt.set,eq]
  rfl

/-- MOV RDI,[RSP+24], MOV ESI,256, spill RAX and RDX, all at checked
addresses. Each memory operation uses the preceding operation's state. -/
theorem arguments {b} (ok : check b) (h : Warm x) :
    let sp := x.r RSP
    let a := exec1 (.ld 7 7) (x.set 7 (sp+24))
    let t := exec1 (.movI 6 256) a
    storeQ (storeQ t (sp+16) 0) (sp+8) 2 = args (decode b) x := by
  dsimp only
  rw [decoded ok,load_eq _ _ _ (h.stack _ (by omega) (by omega) false)]
  rw [store_eq _ _ 0 (by decide),store_eq _ _ 2 (by decide)]
  · rfl
  · exact h.stack (x.r RSP+8) (by omega) (by omega) true
  · exact h.stack (x.r RSP+16) (by omega) (by omega) true

structure Entered (x : XSt) : Prop where
  abi : RangeCall (x.r RSP-8) (0x11b900/8) 256 (enter x)
  stable : Stable x (enter x)
  df : (enter x).df = x.df
  regs : ∀ r ∈ saved, (enter x).r r = x.r r
  mem : (enter x).m.mem = X86.upd (X86.upd (X86.upd x.m.mem
    (x.r RSP+16) (x.r 0)) (x.r RSP+8) (x.r 2)) (x.r RSP-8) 0x11e72c

theorem issue (h : CallReady x) : Entered x := by
  have hit : Hit (args site x).m ((args site x).r RSP-8) true :=
    h.stack (x.r RSP-8) (by omega) (by omega) true
  obtain ⟨sp,regs,df,mem,st⟩ := BootCallSite.call_step _ 0x11e72c hit
  have stable : Stable x (enter x) := ⟨st.tlb,st.cr3,st.cpl,st.smap,st.ac,st.pkru⟩
  refine ⟨⟨(regs 7 (by decide)).trans h.pointer,(regs 6 (by decide)).trans rfl,sp,?_,?_⟩,
    stable,df,?_,mem⟩
  · intro i hi
    exact stable.hit (h.data _ (by omega) (by omega) _)
  · intro a lo hi wr
    exact stable.hit (h.stack _ (by omega) (by omega) wr)
  · intro r hr
    have ne : r ≠ RSP ∧ r ≠ 6 ∧ r ≠ 7 := by simp [saved] at hr; unfold RSP; omega
    refine (regs r ne.1).trans ?_
    change ((x.set 7 _).set 6 _).r r = _
    simp [ne.2.1, ne.2.2]

/-- The Form ISA specification at this same entry. The environment shifts
the logical word key back to the low physical cell. It is not the address
mode used by the actual `XSteps`. -/
def logical (x : XSt) : Env :=
  ⟨X86.KBASE,x.r RSP-8,fun a => x.r RSP-56 ≤ a ∧ a < x.r RSP-8,(enter x).m.mem⟩

def Source (x w : XSt) : Prop :=
  ∃ u, SRun code (logical x) 0 (view (enter x)) code.length u (Sys.KScrub.scrubCost 256) 2822 ∧
    Sys.KScrub.Cleared (view (enter x)) u 256 ∧ Sys.KScrub.Preserved (view (enter x)) u ∧
    ∀ k, (8*k < x.r RSP-56 ∨ x.r RSP-8 ≤ 8*k) → w.m.mem (8*k) = u.mem k

private theorem source (h : Stack x) (e : Entered x)
    (r : RangeResult (x.r RSP-8) (0x11b900/8) 256 (enter x) w) : Source x w := by
  have a : (view (enter x)).regs 0 = 0x11b900/8 := e.abi.arg
  have b : (view (enter x)).regs 1 = 256 := e.abi.count
  have top := h.hi
  have ar : Arena (logical x) ((view (enter x)).regs 0) ((view (enter x)).regs 1) := by
    rw [a,b]
    refine ⟨by decide,?_⟩
    intro i hi
    simp only [Win,logical,X86.KBASE]
    omega
  obtain ⟨u,run,z,p⟩ := safe_run _ ar
  rw [b] at run z
  refine ⟨u,run,z,p,?_⟩
  intro k hk
  rw [z k,a]
  split
  · have erased := r.clear (k-0x11b900/8) (by omega)
    rwa [show 0x11b900/8+(k-0x11b900/8) = k by omega] at erased
  · exact r.frame _ (by omega) (by intros; omega)

/-- State immediately *before* RET. Preserve the return word and prove the
return read is legal independently of the projected RET operation. -/
structure AtRet (x w : XSt) : Prop where
  path : XSteps reset 0 (enter x) 28 w 2835
  terminal : fetchX reset 28 = some .ret
  sp : w.r RSP = x.r RSP-8
  slot : X86.xlate w.m (w.r RSP) false = (some (w.r RSP),w.m.tlb,0,w.m.mem)
  target : w.m.mem (w.r RSP) = 0x11e72c
  stable : Stable x w
  df : w.df = x.df
  regs : ∀ r ∈ saved, w.r r = x.r r
  pair : w.m.mem (x.r RSP+16) = x.r 0 ∧ w.m.mem (x.r RSP+8) = x.r 2
  clean : Clean w
  frame : ∀ a, ¬ Written (x.r RSP) a → w.m.mem a = x.m.mem a
  source : Source x w

theorem internal (h : CallReady x) : ∃ w, AtRet x w := by
  have e := issue h
  have lo := h.lo
  have hi := h.hi
  obtain ⟨w,run,ret,r⟩ := range_at e.abi (by omega) (by decide) (.inr (by omega))
  have stable := e.stable.trans r.stable
  have caller (a : Nat) (ha : x.r RSP-8 ≤ a) (lt : a < 0x11b900) :
      w.m.mem a = (enter x).m.mem a := r.frame a (.inr ha) (by intros; omega)
  refine ⟨w,run,ret,r.sp,?_,?_,stable,r.df.trans e.df,
    fun q hq => (r.savedRegs q hq).trans (e.regs q hq),?_,?_,?_,source h.toStack e r⟩
  · rw [r.sp]
    exact translate (stable.hit (h.stack _ (by omega) (by omega) false))
  · rw [r.sp,caller _ (by omega) (by omega),e.mem]
    exact ite_eq_left rfl
  · rw [caller _ (by omega) (by omega),caller _ (by omega) (by omega),e.mem]
    simp [X86.upd,show x.r RSP+16 ≠ x.r RSP-8 by omega,
      show x.r RSP+8 ≠ x.r RSP-8 by omega]
  · intro i hi'
    rw [show address i = 8*(0x11b900/8+i) by unfold address; omega]
    exact r.clear i hi'
  · intro a off
    unfold Written at off
    rw [r.frame _ (by omega) (by intro i hi; omega),e.mem]
    simp only [X86.upd,ite_eq_right (show a ≠ x.r RSP-8 by omega),
      ite_eq_right (show a ≠ x.r RSP+8 by omega),ite_eq_right (show a ≠ x.r RSP+16 by omega)]

#print axioms arguments
#print axioms internal

end FormLang.Architecture.ServiceResidentReset
