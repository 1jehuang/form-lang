import FormLang.Backend.X64GuestLow
import FormLang.Backend.X64StackLow

/-! Sequential CPL3 execution of `Invoke.program` with separate physical data
and stack pages. RET is terminal in XSteps, so we also give its exec1 effect
and the translation and contents of the return slot. -/
namespace FormLang.Backend.X64.Guest.Low.Wrapper
open Isa Sys KInvoke KService KBootPages Placement PairedService Invoke
open Dispatch.Low (Stable)

set_option maxRecDepth 4096

abbrev top : Nat := 0x204ff8

def pageVA : Nat := 0x204000

def stackPA (t : Tenant) (v : Nat) := (root t + 5) * 4096 + (v - pageVA)

/-- A writable, dirty cached translation, also usable for reads. -/
def StackHit (t : Tenant) (m : X86.MSt) : Prop :=
  ∃ f, X86.look m.tlb (X86.pcid m) (X86.vpn top) = some f ∧
    X86.dBit f = true ∧ X86.fr f = (root t + 5) * 4096 ∧
    ∀ w, X86.allowed m w (X86.wBit f) (X86.uBit f) (X86.pkOf f) = true

private theorem keep {x y : XSt} {t} (s : Stable x y) (h : StackHit t x.m) : StackHit t y.m := by
  simpa only [StackHit, X86.pcid, X86.allowed, s.tlb, s.cr3, s.cpl, s.smap, s.ac, s.pkru] using h

private def Slot (tenant : Tenant) (m : X86.MSt) (v : Nat) :=
  StackHit tenant m ∧ frame sp v

private theorem carry {x y : XSt} {tenant v} (s : Stable x y) (h : Slot tenant x.m v) :
    Slot tenant y.m v :=
  ⟨keep s h.1,h.2⟩

theorem stack_translate {tenant m v} (h : StackHit tenant m) (hv : frame sp v) (w : Bool) :
    X86.xlate m v w = (some (stackPA tenant v),m.tlb,0,m.mem) := by
  obtain ⟨f,l,d,p,r⟩ := h
  rw [frame_bytes] at hv
  have lo : v < X86.KBASE := by unfold X86.KBASE; omega
  have vpn : X86.vpn v = X86.vpn top := by unfold X86.vpn top; omega
  simp only [X86.xlate, Nat.not_le.mpr lo, ite_false, X86.hitOk, vpn, l, d,
    Bool.or_true, ite_true, Option.getD_some, r, p, stackPA, show v % 4096 = v - pageVA by unfold pageVA; omega]

-- Private adaptation of X64StackLow. The induction tracks physical keys,
-- not virtual addresses, in both the saved values and the frame rule.
variable {tenant : Tenant}
private theorem pushSlot {r : Nat} {t : XSt} (hr : r ≠ RSP) (h : Slot tenant t.m (t.r RSP - 8)) :
    let u := exec1 (.push r) t
    u.r RSP = t.r RSP - 8 ∧ (∀ q, q ≠ RSP → u.r q = t.r q) ∧
    u.m.mem = X86.upd t.m.mem (stackPA tenant (t.r RSP - 8)) (t.r r) ∧ Stable t u := by
  let s := t.set RSP (t.r RSP - 8)
  have eq : s.m.reg RSP = t.r RSP - 8 := by change s.r RSP = _; simp [s]
  have val : s.m.reg r = t.r r := by change s.r r = _; simp [s, hr]
  have tr := stack_translate (m := s.m) h.1 h.2 true
  rw [show exec1 (.push r) t = x86 (.st RSP r) s from rfl]
  simp only [x86, X86.step, eq, tr, val]
  refine ⟨eq, ?_, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  intro q hq
  change s.r q = _
  simp [s, hq]

private theorem popSlot {r : Nat} {t : XSt} (hr : r ≠ RSP) (h : Slot tenant t.m (t.r RSP)) :
    let u := exec1 (.pop r) t
    u.r RSP = t.r RSP + 8 ∧ u.r r = t.m.mem (stackPA tenant (t.r RSP)) ∧
    (∀ q, q ≠ RSP → q ≠ r → u.r q = t.r q) ∧ u.m.mem = t.m.mem ∧ Stable t u := by
  have tr := stack_translate (v := t.m.reg RSP) h.1 h.2 false
  simp only [exec1, x86, X86.step, tr]
  refine ⟨?_, ?_, ?_, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  · simp
  · simp [XSt.set, XSt.r, X86.upd, hr]
  · intro q hq hn
    simp [XSt.set, XSt.r, X86.upd, hq, hn]

private theorem nextSlot (sp k : Nat) : sp - 8 - 8 * k = sp - 8 * (k + 1) := by omega

/-- Pushing a register list: `rsp` drops by `8 * |L|`, the `k`-th pushed register is at
`rsp - 8 (k+1)`, other registers and memory outside the pushed area are unchanged. -/
private theorem pushes : ∀ (L : List Nat) (t : XSt), (∀ r ∈ L, r ≠ RSP) →
    pageVA + 8 * L.length ≤ t.r RSP →
    (∀ k, k < L.length → Slot tenant t.m (t.r RSP - 8 * (k + 1))) →
    let t' := execL (L.map .push) t
    (∀ q, t'.r q = if q = RSP then t.r RSP - 8 * L.length else t.r q) ∧
    (∀ k (hk : k < L.length), t'.m.mem (stackPA tenant (t.r RSP - 8 * (k + 1))) = t.r L[k]) ∧
    (∀ p, p < stackPA tenant (t.r RSP - 8 * L.length) ∨ stackPA tenant (t.r RSP) ≤ p →
      t'.m.mem p = t.m.mem p) ∧ Stable t t'
  | [], t, _, _, _ => by simp [execL]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  | r :: L, t, hL, hs, hits => by
    intro t'
    have hr : r ≠ RSP := hL r (by simp)
    simp only [List.length_cons] at hs
    have e : execL ((r :: L).map .push) t = execL (L.map .push) (exec1 (.push r) t) := rfl
    obtain ⟨r4, rq, hm, st⟩ := pushSlot (t := t) hr (hits 0 (by simp))
    obtain ⟨i1, i2, i3, st'⟩ := pushes L (exec1 (.push r) t) (fun q hq => hL q (by simp [hq]))
      (by rw [r4]; omega) (by
        intro k hk
        rw [r4, nextSlot]
        exact carry st (hits (k+1) (by simpa)))
    simp only [t', e]
    refine ⟨?_, ?_, ?_, st.trans st'⟩
    · intro q; rw [i1, r4]; split
      · exact nextSlot _ _
      · rename_i hq; exact rq q hq
    · intro k hk
      cases k with
      | zero =>
        rw [i3 _ (by rw [r4]; unfold stackPA; omega), hm]; simp [X86.upd]
      | succ k =>
        have := i2 k (by simpa using hk)
        rw [r4, rq _ (hL _ (by simp))] at this
        rw [nextSlot] at this
        simpa using this
    · intro p hp'
      simp only [List.length_cons] at hp'
      rw [i3 _ (by rw [r4]; unfold stackPA at hp' ⊢; omega), hm, X86.upd,
        ite_eq_right (by unfold stackPA at hp' ⊢; omega)]

/-- Popping a duplicate-free register list. -/
private theorem pops : ∀ (L : List Nat) (t : XSt), (∀ r ∈ L, r ≠ RSP) → L.Nodup →
    (∀ k, k < L.length → Slot tenant t.m (t.r RSP + 8 * k)) →
    let t' := execL (L.map .pop) t
    t'.r RSP = t.r RSP + 8 * L.length ∧
    (∀ k (hk : k < L.length), t'.r L[k] = t.m.mem (stackPA tenant (t.r RSP + 8 * k))) ∧
    (∀ q, q ≠ RSP → q ∉ L → t'.r q = t.r q) ∧ t'.m.mem = t.m.mem ∧ Stable t t'
  | [], t, _, _, _ => by simp [execL]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  | r :: L, t, hL, hnd, hs => by
    intro t'
    have hr : r ≠ RSP := hL r (by simp)
    have e : execL ((r :: L).map .pop) t = execL (L.map .pop) (exec1 (.pop r) t) := rfl
    obtain ⟨r4, rr, rq, hm, st⟩ := popSlot (t := t) hr (hs 0 (by simp))
    have hnd' := List.nodup_cons.mp hnd
    obtain ⟨i1, i2, i3, i4, st'⟩ := pops L (exec1 (.pop r) t) (fun q hq => hL q (by simp [hq]))
      hnd'.2 (by
        intro k hk
        rw [r4, show t.r RSP + 8 + 8 * k = t.r RSP + 8 * (k + 1) by omega]
        exact carry st (hs (k+1) (by simpa)))
    simp only [t', e]
    refine ⟨by rw [i1, r4, List.length_cons]; omega, ?_, ?_, by rw [i4, hm], st.trans st'⟩
    · intro k hk
      cases k with
      | zero => simp only [List.getElem_cons_zero]; rw [i3 r hr hnd'.1, rr]; simp
      | succ k =>
        simp only [List.getElem_cons_succ]
        rw [i2 k (by simpa using hk), hm, r4]; congr 2; omega
    · intro q h1 h2
      simp at h2
      rw [i3 q h1 h2.2, rq q h1 h2.1]

-- Only the terminal instruction changes. No step can consume RET.
private theorem splice {P : List XInstr} (tail : List XInstr) {i j s z n}
    (h : XSteps (P ++ [.ret]) i s j z n) : XSteps (P ++ tail) i s j z n := by
  induction h with
  | refl => exact .refl
  | @step pc x op _ _ _ _ hf hn _ ih =>
    refine .step ?_ hn ih
    unfold fetchX at hf ⊢
    split at hf
    · next pos =>
      rw [ite_eq_left pos]
      by_cases lt : pc.toNat < P.length
      · rw [List.getElem?_append_left lt] at hf ⊢; exact hf
      rw [List.getElem?_append_right (by omega)] at hf
      cases e : pc.toNat - P.length with
      | zero => simp [e] at hf; subst op; contradiction
      | succ k => simp [e] at hf
    · contradiction

private def core := guestProgram.dropLast

def exitPC : Int := 7 + stop + 8

private theorem wrap {s y n} (h : XSteps guestProgram 0 (execL (pro 0) s) stop y n) :
    XSteps program 0 s exitPC (execL suffix y) (7+n+8) := by
  have pre : XSteps program 0 s 7 (execL (pro 0) s) 7 :=
    run_seq program body (pro 0) [] s rfl (by decide)
  have mid : XSteps program 7 (execL (pro 0) s) (7+stop) y n :=
    (splice (P := core) (suffix ++ [XInstr.ret]) h).shift (pro 0)
  have post : XSteps program (7+stop) y exitPC (execL suffix y) 8 :=
    run_seq program [.ret] suffix (pro 0 ++ core) y rfl (by decide)
  exact (pre.trans mid).trans post

theorem terminal : fetchX program exitPC = some .ret := by rfl

structure Entry (b : ByteArray) (t : Tenant) (q : Request) (x : XSt) : Prop where
  hit : Hit t x.m
  stack : StackHit t x.m
  rsp : x.r RSP = top
  df : x.df = false
  arg : x.r 7 = q.input.toNat
  ptr : x.r 6 = cursor t
  len : x.r 2 = q.code.length
  gas : x.r 1 = q.code.length
  fit : ∀ u, x.r u < W
  payload : ∀ j, j < q.code.length → x.m.mem (dataPA t + 24 + 8*j) = entry b (root t+4) (3+j)

def Outside (t : Tenant) (p : Nat) := p < stackPA t (top - 48) ∨ stackPA t top ≤ p

private structure Pushed (t : Tenant) (x u : XSt) : Prop where
  zero : u.r GP = 0
  regs : ∀ r, r ≠ GP → r ≠ RSP → u.r r = x.r r
  stable : Stable x u
  rsp : u.r RSP = top - 48
  slots : ∀ k (hk : k < saved.length), u.m.mem (stackPA t (top - 8*(k+1))) = x.r saved[k]
  outside : ∀ p, Outside t p → u.m.mem p = x.m.mem p

private theorem push {t : Tenant} {x : XSt} (stack : StackHit t x.m) (rsp : x.r RSP = top) :
    Pushed t x (execL (pro 0) x) := by
  obtain ⟨regs,slots,out,st⟩ := pushes (tenant := t) saved x (by decide)
    (by rw [rsp]; decide) (by
      intro k hk
      refine ⟨stack,?_⟩
      change k < 6 at hk
      rw [frame_bytes,rsp]; unfold top; omega)
  simp only [rsp,show saved.length = 6 from rfl] at regs slots out
  rw [show execL (pro 0) x = (execL (saved.map .push) x).set GP 0 by
    simp only [pro,execL_append]; rfl]
  generalize execL (saved.map XInstr.push) x = u at *
  refine ⟨by simp, ?_,st.trans ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,by simp [regs,RSP,GP],slots,out⟩
  intro r hg hs
  simp [regs,hg,hs]

private theorem Pushed.hit {t x u} (p : Pushed t x u) (h : Hit t x.m) : Hit t u.m := by
  simpa only [Hit, X86.pcid, X86.allowed, p.stable.tlb, p.stable.cr3, p.stable.cpl,
    p.stable.smap, p.stable.ac, p.stable.pkru] using h

private theorem Pushed.fit {t x u} (p : Pushed t x u) (h : ∀ r, x.r r < W) : ∀ r, u.r r < W := by
  intro r
  by_cases hg : r = GP
  · rw [hg,p.zero]; decide
  by_cases hs : r = RSP
  · rw [hs,p.rsp]; decide
  rw [p.regs r hg hs]; exact h r

private theorem Pushed.ready {b t q x u} (p : Pushed t x u) (h : Input b t q) (e : Entry b t q x) :
    Low.Entry b t q u := by
  refine ⟨p.hit e.hit, p.zero, ?_, ?_, ?_, ?_, p.fit e.fit, ?_⟩
  · exact (p.regs 7 (by decide) (by decide)).trans e.arg
  · exact (p.regs 6 (by decide) (by decide)).trans e.ptr
  · exact (p.regs 2 (by decide) (by decide)).trans e.len
  · exact (p.regs 1 (by decide) (by decide)).trans e.gas
  · intro j hj
    rw [p.outside _ (Or.inl ?_),e.payload j hj]
    have := h.len
    unfold stackPA dataPA top pageVA; omega

/-- Reuse the actual paired prologue, including its six saved words and
cleared GP, when reasoning about loads inside an Invoke prefix. -/
theorem Entry.body {b t q x} (e : Entry b t q x) (h : Input b t q) :
    Low.Entry b t q (execL (pro 0) x) :=
  (push e.stack e.rsp).ready h e

private theorem stable_fixed {x y : XSt} (h : fixed y = fixed x) : Stable x y :=
  by
    have eq {α : Type} (f : X86.MSt → α) := congrArg f h
    exact ⟨eq X86.MSt.tlb, eq X86.MSt.cr3, eq X86.MSt.cpl,
      eq X86.MSt.smap, eq X86.MSt.ac, eq X86.MSt.pkru⟩

private structure Restored (t : Tenant) (x y z : XSt) : Prop where
  stable : Stable x z
  rsp : z.r RSP = x.r RSP
  regs : ∀ r ∈ saved, z.r r = x.r r
  ok : z.r 0 = y.r 8
  value : z.r 2 = y.r 9
  keep8 : z.r 8 = y.r 8
  keep9 : z.r 9 = y.r 9
  outside : ∀ p, Outside t p → z.m.mem p = x.m.mem p
  slots : ∀ k (hk : k < saved.length), z.m.mem (stackPA t (top - 8*(k+1))) = x.r saved[k]

private theorem pop {t : Tenant} {x u y : XSt} (stack : StackHit t x.m) (sp : x.r RSP = top)
    (p : Pushed t x u) (ctxBody : fixed y = fixed u) (bodySp : y.r RSP = u.r RSP) : Restored t x y (execL suffix y) := by
  have memory := congrArg X86.MSt.mem ctxBody
  change y.m.mem = u.m.mem at memory
  let v := execL results y
  have vs : v.r RSP = top - 48 := bodySp.trans p.rsp
  have st : Stable x v := (p.stable.trans (stable_fixed ctxBody)).trans ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨rsp,regs,other,mem,ctx⟩ := pops (tenant := t) saved.reverse v (by decide) (by decide) (by
    intro k hk
    refine ⟨keep st stack,?_⟩
    change k < 6 at hk
    rw [frame_bytes,vs]; unfold top; omega)
  rw [suffix,execL_append,epi]
  change Restored t x y (execL (saved.reverse.map .pop) v)
  refine ⟨st.trans ctx,?_,?_,other 0 (by decide) (by decide),other 2 (by decide) (by decide),
    other 8 (by decide) (by decide),other 9 (by decide) (by decide),?_,?_⟩
  · rw [rsp,vs,sp]; rfl
  · intro r hr
    obtain ⟨k,hk,rfl⟩ := List.getElem_of_mem (List.mem_reverse.mpr hr)
    rw [regs k hk,List.getElem_reverse,vs]
    change y.m.mem _ = _
    have six : saved.length = 6 := rfl
    rw [List.length_reverse] at hk
    rw [memory,← p.slots (saved.length - 1 - k) (by omega)]
    exact congrArg (fun j => u.m.mem (stackPA t j)) (by unfold top; omega)
  · intro i hi
    rw [mem]
    change y.m.mem i = _
    rw [memory,p.outside i hi]
  · intro k hk
    rw [mem]
    change y.m.mem _ = _
    rw [memory,p.slots k hk]

private theorem returned {s v : XSt} {n : Nat} (run : XSteps program 0 s exitPC v n)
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

def response (z : XSt) : Response :=
  if z.r 0 = 1 then .result (UInt8.ofNat (z.r 2)) else .invalid

def address (t : Tenant) (x : XSt) := UInt64.ofNat (x.m.mem (stackPA t top))

structure Post (b : ByteArray) (t : Tenant) (q : Request) (x z : XSt) (n : Nat) : Prop where
  atRet : fetchX program exitPC = some .ret
  stable : Stable x z
  stack : z.r RSP = x.r RSP
  restored : ∀ r ∈ saved, z.r r = x.r r
  outside : ∀ p, Outside t p → z.m.mem p = x.m.mem p
  slot : X86.xlate z.m (z.r RSP) false = (some (stackPA t top),z.m.tlb,0,z.m.mem)
  intact : address t z = address t x
  abi : ∀ rip, Hardware.SysVLeaf.returned (proj x rip) (proj (exec1 .ret z) (address t z)) (address t x)
  canonical : (z.r 0 = 0 ∧ z.r 2 = 0) ∨ (z.r 0 = 1 ∧ z.r 2 < 256)
  answer : response z = (engine q.input q.code).elim .invalid Response.result
  predicted : predict b t = some (response z)
  bound : n ≤ 95 * q.code.length + 75

private theorem finish {b t q x u y z n} (e : Entry b t q x) (p : Low.Post b t q u y n)
    (r : Restored t x y z) (run : XSteps program 0 x exitPC z (7+n+8)) :
    Post b t q x z (7+n+8) := by
  have ra : address t z = address t x := by
    unfold address; rw [r.outside _ (Or.inr (Nat.le_refl _))]
  have ans : response z = reply y := by unfold response reply; rw [r.ok,r.value]
  refine ⟨terminal,r.stable,r.rsp,r.regs,r.outside,?_,ra,?_,by rw [r.ok,r.value]; exact p.canonical,ans.trans p.answer,
    by rw [ans,p.predicted],by have := p.bound; omega⟩
  · rw [r.rsp,e.rsp]
    exact stack_translate (keep r.stable e.stack) ((frame_bytes _).mpr (by decide)) false
  · intro rip
    rw [ra]
    apply returned run r.regs r.rsp
    refine ⟨?_,e.df⟩
    change (UInt64.ofNat (x.r RSP)).toNat % 16 = 8
    rw [e.rsp]; decide

private theorem executeWithSlots {b t q x} (h : Input b t q) (e : Entry b t q x) :
    ∃ z n, XSteps program 0 x exitPC z n ∧ Post b t q x z n ∧
      z.r 8 = z.r 0 ∧ z.r 9 = z.r 2 ∧
      ∀ k (hk : k < saved.length), z.m.mem (stackPA t (top - 8*(k+1))) = x.r saved[k] := by
  have p := push e.stack e.rsp
  obtain ⟨y,n,path,post⟩ := Low.execute h (p.ready h e)
  have run := wrap path
  have r := pop e.stack e.rsp p post.context post.stack
  exact ⟨_,_,run,finish e post r run,r.keep8.trans r.ok.symm,r.keep9.trans r.value.symm,r.slots⟩

/-- Full sequential wrapper, counting instructions up to but excluding RET. -/
theorem execute {b t q x} (h : Input b t q) (e : Entry b t q x) :
    ∃ z n, XSteps program 0 x exitPC z n ∧ Post b t q x z n := by
  obtain ⟨z,n,run,post,_⟩ := executeWithSlots h e
  exact ⟨z,n,run,post⟩

/-- POP restores the registers without clearing their saved words at RET. -/
theorem slots {b t q x z n} (h : Input b t q) (e : Entry b t q x)
    (path : XSteps program 0 x exitPC z n) (k : Nat) (hk : k < saved.length) :
    z.m.mem (stackPA t (top - 8*(k+1))) = x.r saved[k] := by
  obtain ⟨_,_,run,_,_,_,words⟩ := executeWithSlots h e
  obtain ⟨rfl,rfl⟩ := ret_det terminal path run
  exact words k hk

/-- At RET, the saved registers and both result sources still fit in a word. -/
theorem survivor {b t q x z n} (h : Input b t q) (e : Entry b t q x)
    (path : XSteps program 0 x exitPC z n) : ∀ r ∈ [5,8,9,12], z.r r < 2^64 := by
  obtain ⟨_,_,run,post,h8,h9,_⟩ := executeWithSlots h e
  obtain ⟨rfl,rfl⟩ := ret_det terminal path run
  have canon := post.canonical
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · rw [post.restored 5 (by decide)]; exact e.fit 5
  · rw [h8]; omega
  · rw [h9]; omega
  · rw [post.restored 12 (by decide)]; exact e.fit 12

/-- The paired payload follows three header words. Count the prologue,
body and epilogue up to, but not including, the terminal RET. -/
theorem paired_price {b t q x z n} (h : Input b t q) (e : Entry b t q x)
    (path : XSteps program 0 x exitPC z n) : n = 22 + meter q.input.toNat q.code := by
  have a := e.body h
  obtain ⟨_,_,body,_⟩ := Low.execute h a
  have cost := Low.paired_price h a body
  have count := (ret_det terminal path (wrap body)).2
  omega

theorem every_return {b t q x z n} (h : Input b t q) (e : Entry b t q x)
    (path : XSteps program 0 x exitPC z n) : Post b t q x z n := by
  obtain ⟨_,_,run,post⟩ := execute h e
  obtain ⟨rfl,rfl⟩ := ret_det terminal path run
  exact post

/-- The same physical image and data translation as Low.input, with the
pre-prologue RSP and an additional dirty user stack translation. -/
def input (b : ByteArray) (t : Tenant) (rest : Nat → Nat) : XSt :=
  let x := (Low.input b t rest).set RSP top
  { x with m := { x.m with
    tlb := fun q v =>
      if q = 0 ∧ v = X86.vpn top then some (2^63 + (root t + 5)*4096 + 0x46)
      else x.m.tlb q v } }

theorem ready {b t q} (h : Input b t q) (rest : Nat → Nat) : Entry b t q (input b t rest) := by
  have e := Low.ready h rest
  refine ⟨?_,?_,rfl,rfl,e.arg,e.ptr,e.len,e.gas,?_,e.payload⟩
  · obtain ⟨c,f,l,p,r⟩ := e.hit
    refine ⟨c,f,?_,p,r⟩
    have ne : X86.vpn (dataVA t) ≠ X86.vpn top := by cases t <;> decide
    simpa only [input,XSt.set,X86.look,ne,and_false,ite_false,X86.pcid] using l
  · refine ⟨2^63 + (root t + 5)*4096 + 70,?_,?_,?_,?_⟩
    · simp [input,XSt.set,Low.input,X86.look,X86.pcid]
    · cases t <;> decide
    · cases t <;> decide
    · intro w; simp only [input,XSt.set,Low.input,X86.allowed]; cases t <;> cases w <;> decide
  · intro r
    change ((Low.input b t rest).set RSP top).r r < W
    rw [set_r]; split
    · decide
    · exact e.fit r

/-- The stipulated hits agree with Placement's checked page walks. This
constructs an entry, not a boot run or a derivation of TLB population. -/
theorem paired {b t q} (h : Input b t q) (rest : Nat → Nat) :
    let x := input b t rest
    x.m.cr3 = jobCR3 b t ∧ x.m.cpl = 3 ∧
    (∀ j, j < q.code.length →
      Walk b (x.m.cr3 / 4096) .read (8 * (cursor t + j)) (dataPA t + 24 + 8*j) ∧
      X86.xlate x.m (8 * (cursor t + j)) false =
        (some (dataPA t + 24 + 8*j),x.m.tlb,0,x.m.mem)) ∧
    (∀ v, frame sp v → ∀ w : Bool,
      Walk b (x.m.cr3 / 4096) (if w then .write else .read) v (stackPA t v) ∧
      X86.xlate x.m v w = (some (stackPA t v),x.m.tlb,0,x.m.mem)) ∧
    ∃ z n, XSteps program 0 x exitPC z n ∧ Post b t q x z n := by
  intro x
  have pages : KBootPages.accept b := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h.image).1).1
  have cr : x.m.cr3 = jobCR3 b t := by
    simp only [KBootPages.accept,Bool.and_eq_true,List.all_eq_true,beq_iff_eq] at pages
    exact (pages.2 t (by cases t <;> simp)).symm
  have e := ready h rest
  refine ⟨cr,e.hit.1,?_,?_,execute h e⟩
  · intro j hj
    have lt := Nat.lt_of_lt_of_le hj h.len
    refine ⟨?_,(Low.translate e.hit lt).2⟩
    have off : 8 * (cursor t + j) = dataVA t + (24 + 8*j) := by
      cases t <;> simp [cursor,dataVA,slot] <;> omega
    rw [cr,off,data_walk pages t .read (by omega)]
    exact ⟨by decide,Nat.add_assoc ..⟩
  · intro v hv w
    refine ⟨?_,stack_translate e.stack hv w⟩
    rw [cr,stack_walk pages t _ hv]
    exact ⟨by cases w <;> decide,rfl⟩

/-- The prologue cannot overwrite the headerless payload. The only modified
argument at body entry is the private GP, which is explicitly reset. -/
private theorem Pushed.staged {t x u q} (p : Pushed t x u) (e : Low.Staged t q x) :
    Low.Staged t q u := by
  refine ⟨p.hit e.hit, e.small, ?_, ?_, ?_, ?_, p.fit e.fit, ?_⟩
  · exact (p.regs 7 (by decide) (by decide)).trans e.arg
  · exact (p.regs 6 (by decide) (by decide)).trans e.ptr
  · exact (p.regs 2 (by decide) (by decide)).trans e.len
  · exact (p.regs 1 (by decide) (by decide)).trans e.gas
  · intro j hj
    rw [p.outside _ (Or.inl ?_), e.payload j hj]
    have := e.small
    unfold stackPA dataPA top pageVA; omega

/-- Effects immediately before RET, without an assumption about which ELF
originally supplied the payload or the contents of a paired ABI header. -/
structure StagedReturn (t : Tenant) (q : Request) (x z : XSt) (n : Nat) : Prop where
  atRet : fetchX program exitPC = some .ret
  stable : Stable x z
  stack : z.r RSP = top
  restored : ∀ r ∈ saved, z.r r = x.r r
  outside : ∀ p, Outside t p → z.m.mem p = x.m.mem p
  slot : X86.xlate z.m (z.r RSP) false = (some (stackPA t top),z.m.tlb,0,z.m.mem)
  canonical : (z.r 0 = 0 ∧ z.r 2 = 0) ∨ (z.r 0 = 1 ∧ z.r 2 < 256)
  answer : response z = (engine q.input q.code).elim .invalid Response.result
  bound : n ≤ 95 * q.code.length + 75

/-- Every path to this RET has the same price. The generated wrapper adds
seven prologue and eight epilogue instructions to the metered body. -/
theorem staged_price {t q x z n} (e : Low.Staged t q x) (stack : StackHit t x.m)
    (rsp : x.r RSP = top) (path : XSteps program 0 x exitPC z n) :
    n = 22 + meter q.input.toNat q.code := by
  have p := push stack rsp
  obtain ⟨y,m,body,_,_,_,_,eq⟩ := Low.staged_meter (p.staged e) p.zero
  have := (ret_det terminal path (wrap body)).2
  omega

/-- Includes the six pushes, generated body, result moves and six pops. The
terminal RET and the caller's INT are separate control transfers. -/
theorem staged_execute {t q x} (e : Low.Staged t q x) (stack : StackHit t x.m)
    (rsp : x.r RSP = top) :
    ∃ z n, XSteps program 0 x exitPC z n ∧ StagedReturn t q x z n := by
  have p := push stack rsp
  obtain ⟨y,n,path,ctx,sp,answer,canon,bound⟩ := Low.staged_execute (p.staged e) p.zero
  have r := pop stack rsp p ctx sp
  refine ⟨_,_,wrap path,terminal,r.stable,r.rsp.trans rsp,r.regs,r.outside,?_,?_,?_,by omega⟩
  · rw [r.rsp,rsp]
    exact stack_translate (keep r.stable stack) ((frame_bytes _).mpr (by decide)) false
  · rw [r.ok,r.value]; exact canon
  · unfold response; rw [r.ok,r.value]; exact answer

end FormLang.Backend.X64.Guest.Low.Wrapper
