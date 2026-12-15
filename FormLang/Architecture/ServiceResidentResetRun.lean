import FormLang.Architecture.ServiceResidentResetCall

/-! From the projected normal guest return PC 0x11e713 to the answer test at
0x11ea01. This counts instructions, not cycles. The controller prologue,
other paths, instruction fetch, publication and transport are not assumed to
have run. The RET projection requires the actual checked return word and a
permitted read. The reset and readback share the same memory. -/
namespace FormLang.Architecture.ServiceResidentReset
open Backend.X64
open Scrub.Low (byte)
open Dispatch.Low (Hit Stable touch translate)
open Guest.Low.Wrapper (response)

variable {b : ByteArray} {x w y z : XSt} {pc n : Nat}

/-- The controller preserves an extra byte at `sp+39`, in the high byte
of the aligned cell at `sp+32`. It is not a word read at an unaligned key. -/
def reload (c : Operands) (u : XSt) :=
  let sp := u.r RSP
  let a := (touch u (sp+c.loadByte)).set 8 (byte u (sp+c.loadByte))
  let t := (touch a (sp+c.loadIndex)).set 9 (a.m.mem (sp+c.loadIndex))
  let s := (touch t (sp+c.loadAX)).set 0 (t.m.mem (sp+c.loadAX))
  (touch s (sp+c.loadDX)).set 2 (s.m.mem (sp+c.loadDX))

def resume (b : ByteArray) (w : XSt) : Option XSt :=
  if check b && w.m.mem (w.r RSP) == 0x11e72c then
    some (reload (decode b) (exec1 .ret w))
  else none

private theorem load_byte (x : XSt) (a : Nat) (hit : Hit x.m a false) :
    exec1 (.ldz 1 8 8) (x.set 8 a) = (touch x a).set 8 (byte x a) := by
  have tr := translate (m := (x.set 8 a).m) (a := a) (w := false) hit
  have addr : (x.set 8 a).r 8 = a := rfl
  have eq : X86.upd (X86.upd x.m.reg 8 a) 8 (byte x a) = X86.upd x.m.reg 8 (byte x a) := by
    funext k
    by_cases h : k = 8 <;> simp [X86.upd,h]
  simp only [exec1,subLd,addr,tr]
  unfold byte at eq ⊢
  simp only [touch,XSt.set,eq]
  rfl

def loadPair (t : XSt) (sp : Nat) :=
  let s := exec1 (.ld 0 0) (t.set 0 (sp+16))
  exec1 (.ld 2 2) (s.set 2 (sp+8))

/-- Address the post-RET stack with the four linked displacements. Each
read uses the translation and cache state of the preceding read. -/
def loads (u : XSt) :=
  let sp := u.r RSP
  let a := exec1 (.ldz 1 8 8) (u.set 8 (sp+39))
  let t := exec1 (.ld 9 9) (a.set 9 (sp+40))
  loadPair t sp

private theorem loadPair_eq (t : XSt) (sp : Nat) (ax : Hit t.m (sp+16) false)
    (dx : Hit t.m (sp+8) false) :
    loadPair t sp =
      let s := (touch t (sp+16)).set 0 (t.m.mem (sp+16))
      (touch s (sp+8)).set 2 (s.m.mem (sp+8)) := by
  simp only [loadPair,load_eq _ _ _ ax]
  exact load_eq _ _ _ dx

private theorem loads_eq (u : XSt) (hot : ∀ k, k < 48 → Hit u.m (u.r RSP+k) false) :
    loads u = reload site u := by
  let a := (touch u (u.r RSP+39)).set 8 (byte u (u.r RSP+39))
  let t := (touch a (u.r RSP+40)).set 9 (a.m.mem (u.r RSP+40))
  have sa : Stable u a := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  have st : Stable u t := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  have r9 := load_eq a (u.r RSP+40) 9 (sa.hit (hot 40 (by decide)))
  have pair := loadPair_eq t (u.r RSP) (st.hit (hot 16 (by decide))) (st.hit (hot 8 (by decide)))
  have first := load_byte _ _ (hot 39 (by decide))
  have second := congrArg (fun v => exec1 (.ld 9 9) (v.set 9 (u.r RSP+40))) first
  exact (congrArg (fun v => loadPair v (u.r RSP)) (second.trans r9)).trans pair

theorem AtRet.resume_loads (r : AtRet x w) (ok : check b) (h : CallReady x) :
    resume b w = some (loads (exec1 .ret w)) := by
  have lo := h.lo
  have sp : (exec1 .ret w).r RSP = x.r RSP := by change w.r RSP + 8 = _; rw [r.sp]; omega
  rw [resume,ite_eq_left (by simp [ok,r.target]),decoded ok,loads_eq]
  intro k hk
  rw [sp]
  exact r.stable.hit (h.stack _ (by omega) (by omega) false)

structure Reloaded (x w z : XSt) : Prop where
  memory : z.m.mem = w.m.mem
  stable : Stable x z
  sp : z.r RSP = x.r RSP
  df : z.df = x.df
  regs : ∀ r ∈ saved, z.r r = x.r r
  pair : z.r 0 = x.r 0 ∧ z.r 2 = x.r 2
  extra : z.r 8 = byte x (x.r RSP+39)
  start : z.r 9 = 0
  clean : Clean z

theorem AtRet.reloaded (r : AtRet x w) (ok : check b) (h : Ready x) :
    ∃ z, resume b w = some z ∧ Reloaded x w z := by
  have lo := h.lo
  have hi := h.hi
  have sp : (exec1 .ret w).r RSP = x.r RSP := by change w.r RSP + 8 = _; rw [r.sp]; omega
  have keep (k : Nat) (l : 24 ≤ k) (t : k < 48) :
      w.m.mem (x.r RSP+k) = x.m.mem (x.r RSP+k) :=
    r.frame _ (by unfold Written; omega)
  refine ⟨reload site (exec1 .ret w),?_,rfl,?_,sp,r.df,?_,?_,?_,?_,r.clean⟩
  · rw [resume,ite_eq_left (by simp [ok,r.target]),decoded ok]
  · exact ⟨r.stable.tlb,r.stable.cr3,r.stable.cpl,r.stable.smap,r.stable.ac,r.stable.pkru⟩
  · intro q hq
    have eq := r.regs q hq
    simp [saved] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> exact eq
  · change w.m.mem ((exec1 .ret w).r RSP+16) = _ ∧ w.m.mem ((exec1 .ret w).r RSP+8) = _
    rw [sp]; exact r.pair
  · change byte w ((exec1 .ret w).r RSP+39) = _
    have align := h.align
    rw [sp,byte,byte,show cell (x.r RSP+39) = x.r RSP+32 by unfold cell; omega,
      keep 32 (by decide) (by decide)]
  · change w.m.mem ((exec1 .ret w).r RSP+40) = 0
    rw [sp,keep 40 (by decide) (by decide),h.index]

/-- Counts: four MOVs and CALL, the backend path, one projected RET,
four reloads and JMP, then the actual readback path. No success, correct
entry arguments, or scan postcondition is built into this relation. -/
structure Trace (b : ByteArray) (x : XSt) (pc : Nat) (y : XSt) (n : Nat) : Prop where
  admitted : check b
  steps : ∃ w z k m, XSteps Scrub.reset 0 (enter x) 28 w k ∧
    fetchX Scrub.reset 28 = some .ret ∧
    X86.xlate w.m (w.r RSP) false = (some (w.r RSP),w.m.tlb,0,w.m.mem) ∧
    resume b w = some z ∧ Scan z pc y m ∧ n = 5 + k + 1 + 5 + m

theorem Trace.unique {pc' n'} (a : Trace b x pc y n) (d : Trace b x pc' z n') :
    pc = pc' ∧ y = z ∧ n = n' := by
  obtain ⟨_,_,_,_,p,ret,_,r,s,rfl⟩ := a.steps
  obtain ⟨_,_,_,_,q,_,_,t,u,rfl⟩ := d.steps
  obtain ⟨rfl,rfl⟩ := ret_det ret p q
  cases Option.some.inj (r.symm.trans t)
  obtain ⟨rfl,rfl,rfl⟩ := s.unique u
  exact ⟨rfl,rfl,rfl⟩

/-- The ABI pair, callee-saved registers, untouched memory and all 2048
staging bytes refer to states on a single sequential path. -/
structure Post (x y : XSt) : Prop where
  stack : Stack x
  sp : y.r RSP = x.r RSP
  df : y.df = x.df
  regs : ∀ r ∈ saved, y.r r = x.r r
  stable : Stable x y
  pair : y.r 0 = x.r 0 ∧ y.r 2 = x.r 2
  extra : y.r 8 = byte x (x.r RSP+39)
  counter : y.r 9 = 256
  clean : Clean y
  frame : ∀ a, ¬ Written (x.r RSP) a → y.m.mem a = x.m.mem a

theorem Clean.bytes (clean : Clean y) (a : Nat) (lo : 0x11b900 ≤ a) (hi : a < 0x11c100) :
    byte y a = 0 := by
  have eq := clean ((a-0x11b900)/8) (by omega)
  rw [show address ((a-0x11b900)/8) = cell a by unfold address cell; omega] at eq
  simp [byte,eq,Isa.getB]

theorem Post.bytes (p : Post x y) (a : Nat) (away : ¬ Written (x.r RSP) a) :
    byte y a = byte x a := by
  have := p.stack.align
  have := p.stack.lo
  unfold Written at away
  rw [byte,byte,p.frame _ (by unfold Written cell; omega)]

theorem Post.answer (p : Post x y) : response y = response x := by
  rw [response,response,p.pair.1,p.pair.2]

/-- All 16 owner records, slot bytes, the scheduling page (not just the
cursor) and both ticket words survive. -/
structure Protected (x y : XSt) : Prop where
  bank : ∀ i, i < 16 → y.m.mem (0x11b800+16*i) = x.m.mem (0x11b800+16*i) ∧
    y.m.mem (0x11b808+16*i) = x.m.mem (0x11b808+16*i)
  ring : ∀ i, i < 512 → y.m.mem (0x600000+8*i) = x.m.mem (0x600000+8*i)
  tickets : y.m.mem 0x11b400 = x.m.mem 0x11b400 ∧ y.m.mem 0x11b408 = x.m.mem 0x11b408
  slots : ∀ i, i < 16 → ∀ d, d < 271 →
    byte y (0x11c100+271*i+d) = byte x (0x11c100+271*i+d)

theorem protected_of_frame (keep : ∀ a, 0x11b020 ≤ a → (a < 0x11b900 ∨ 0x11c100 ≤ a) →
    y.m.mem a = x.m.mem a) : Protected x y := by
  refine ⟨fun i hi => ⟨keep _ (by omega) (by omega),keep _ (by omega) (by omega)⟩,
    fun i hi => keep _ (by omega) (by omega),⟨keep _ (by decide) (by decide),
      keep _ (by decide) (by decide)⟩,?_⟩
  intro i hi d hd
  rw [byte,byte,keep _ (by unfold cell; omega) (by unfold cell; omega)]

theorem Post.protected (p : Post x y) : Protected x y := by
  have := p.stack.hi
  exact protected_of_frame fun _ _ _ => p.frame _ (by unfold Written; omega)

private theorem after_scan (h : Ready x) (r : AtRet x w) (l : Reloaded x w z)
    (s : Scan z pc y n) : Post x y := by
  have a := s.result
  have final := (s.complete l.start l.clean).2.1
  have reg (q : Nat) (ne : q ≠ 9 ∧ q ≠ 1) : y.r q = z.r q := a.regs q ne.1 ne.2
  refine ⟨h.toStack,(reg RSP (by decide)).trans l.sp,a.df.trans l.df,?_,
    l.stable.trans a.stable,⟨(reg 0 (by decide)).trans l.pair.1,(reg 2 (by decide)).trans l.pair.2⟩,
    (reg 8 (by decide)).trans l.extra,final,?_,?_⟩
  · intro q hq
    exact (reg q (by simp [saved] at hq; omega)).trans (l.regs q hq)
  · intro i hi
    rw [a.memory]; exact l.clean i hi
  · intro a' off
    rw [a.memory,l.memory]; exact r.frame _ off

/-- 2835 backend steps, 1280 scan steps and 11 other instructions. The
separate source path costs `KScrub.scrubCost 256`. -/
theorem execute (ok : check b) (h : Ready x) :
    ∃ y, Trace b x 0x11ea01 y 4126 ∧ Post x y := by
  obtain ⟨w,r⟩ := internal h.toCallReady
  obtain ⟨z,back,l⟩ := r.reloaded ok h
  have hot : Readable z := by
    intro i hi
    exact l.stable.hit (h.data _ (by unfold address; omega) (by unfold address; omega) false)
  obtain ⟨pc,y,n,s⟩ := Scan.total hot (by rw [l.start]; decide)
  obtain ⟨rfl,_,_,rfl⟩ := s.complete l.start l.clean
  exact ⟨y,⟨ok,w,z,2835,1280,r.path,r.terminal,r.slot,back,s,rfl⟩,after_scan h r l s⟩

/-- Any completed trace, not just a chosen success witness. -/
theorem Trace.result (t : Trace b x pc y n) (h : Ready x) :
    pc = 0x11ea01 ∧ n = 4126 ∧ Post x y := by
  obtain ⟨_,a,r⟩ := execute t.admitted h
  obtain ⟨pc,rfl,k⟩ := t.unique a
  exact ⟨pc,k,r⟩

/-- Recover the source run, terminal state, translated reloads and readback
from the very trace which supplied the final machine. -/
theorem Trace.witness (t : Trace b x pc y n) (h : Ready x) :
    Linked b ∧ ∃ w, AtRet x w ∧
      let z := loads (exec1 .ret w)
      resume b w = some z ∧ Reloaded x w z ∧ Scan z pc y 1280 := by
  obtain ⟨w,r⟩ := internal h.toCallReady
  obtain ⟨_,_,_,_,path,_,_,back,s,_⟩ := t.steps
  obtain ⟨rfl,_⟩ := ret_det r.terminal r.path path
  obtain ⟨_,eq,l⟩ := r.reloaded t.admitted h
  cases Option.some.inj (back.symm.trans eq)
  obtain ⟨_,_,_,rfl⟩ := s.complete l.start l.clean
  have read := r.resume_loads t.admitted h.toCallReady
  cases Option.some.inj (back.symm.trans read)
  exact ⟨linked t.admitted,w,r,read,l,s⟩

#print axioms AtRet.resume_loads
#print axioms execute
#print axioms Trace.result
#print axioms Trace.witness
#print axioms Post.bytes
#print axioms Post.protected

end FormLang.Architecture.ServiceResidentReset
