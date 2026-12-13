import FormLang.Architecture.BootByteData
import FormLang.Architecture.BootCacheData
import FormLang.Architecture.BootPauseChain

/-! A returning job's data page after arbitrary peer loads and stores.
Use the normalized X86 table model and the paired flushing MOV CR3 policy.
A non-user global hit could mask the correct mapping, so global absence at
the target and enabled access to key zero are explicit initial conditions. -/
namespace FormLang.Architecture.BootResumeMemory
open X86 X86.Ni Sys.KBootPages BootCacheLive BootCacheWalk BootCacheData
open Backend.X64 Placement

private def base (t : Tenant) (l : Nat) := (Sys.KBootPages.root t + (3-l))*4096

def dataLeaf (t : Tenant) : Leaf :=
  ⟨dataPA t,true,true,false,base t 0 + slot t,true,0⟩

private theorem slotIndex (t : Tenant) : idx (dataVA t) 0 = slot t := by cases t <;> decide

private theorem leaf {b : ByteArray} (cert : check b = true) {m : Nat → Nat}
    (tables : Tables b m) (t : Tenant) :
    (walkL (dataVA t) 0 (base t 0) true true false m).1 = some (dataLeaf t) := by
  have bound : slot t < 512 := by cases t <;> decide
  have eq := tables t 3 (by decide) _ bound
  rw [checked cert t 3 (by decide) _ bound] at eq
  change Same (m (base t 0 + slot t)) _ at eq
  have pres : present (m (base t 0 + slot t)) = true :=
    (same_present eq).trans (by cases t <;> decide)
  rw [walkL,slotIndex,ite_eq_left pres]
  simp only [same_nb eq,same_w eq,same_u eq,same_g eq,same_xd eq,same_pk eq]
  cases t <;> rfl

private theorem upper {b : ByteArray} (cert : check b = true) {m : Nat → Nat}
    (tables : Tables b m) (t : Tenant) (l : Nat) (bound : l+1 ≤ 3) :
    let e := m (base t (l+1) + idx (dataVA t) (l+1))
    present e = true ∧ psBit e = false ∧ wBit e = true ∧ uBit e = true ∧
      xdBit e = false ∧ nextBase e = base t l := by
  have hidx : idx (dataVA t) (l+1) < 512 := Nat.mod_lt _ (by decide)
  have eq := tables t (3-(l+1)) (by omega) _ hidx
  rw [checked cert t _ (by omega) _ hidx] at eq
  change Same (m (base t (l+1) + idx (dataVA t) (l+1))) _ at eq
  dsimp only
  rw [same_present eq,same_ps eq,same_w eq,same_u eq,same_xd eq,same_nb eq]
  have levels : l = 0 ∨ l = 1 ∨ l = 2 := by omega
  rcases levels with rfl | rfl | rfl <;> cases t <;> decide

/-- All hardware A/D variations are allowed at every level. -/
theorem data_walk {b : ByteArray} (cert : check b = true) (t : Tenant) :
    ∀ l, l ≤ 3 → ∀ m, Tables b m →
      (walkL (dataVA t) l (base t l) true true false m).1 = some (dataLeaf t)
  | 0,_,_,tables => leaf cert tables t
  | l+1,hl,m,tables => by
    obtain ⟨p,ps,w,u,x,nb⟩ := upper cert tables t l hl
    rw [walkL,ite_eq_left p]
    simp only [ps,Bool.false_eq_true,and_false,ite_false,w,u,x,nb]
    apply data_walk cert t l (by omega)
    exact tables_preserved tables (sameMem_upd _ _ _ (same_setA _))

private theorem cr {b t s} (r : Ready b t s) (j : Tenant) :
    jobCR3 b j = Sys.KBootPages.root j * 4096 := by
  have cert := r.live.certified
  simp only [accept,Bool.and_eq_true,List.all_eq_true,beq_iff_eq] at cert
  exact cert.2 j (by cases j <;> simp)

private theorem switched {b t s} (r : Ready b t s) (j : Tenant) :
    Ready b j (BootByteWalk.selectRoot b j s) := by
  let u := {s with reg := upd s.reg 4 (jobCR3 b j)}
  have pre : Ready b t u :=
    ⟨⟨r.live.certified,r.live.tables,r.live.activeRoot⟩,fun va k p hk h => r.psc va k p hk h,
      ⟨r.tlb.globals,r.tlb.localFrame⟩,r.user⟩
  exact pre.switch 4 rfl

private theorem cleared {b t s} (r : Ready b t s) (j : Tenant)
    (empty : s.tlb GTAG (vpn (dataVA j)) = none) :
    let u := BootByteWalk.selectRoot b j s
    hitOk u (dataVA j) false = false ∧
    (∀ k key, u.psc (pcid u) k key = none) := by
  have small : jobCR3 b j < 2^63 := by rw [cr r]; cases j <;> decide
  have ne : jobCR3 b j / 2^63 % 2 ≠ 1 := by rw [Nat.div_eq_of_lt small]; decide
  simp [BootByteWalk.selectRoot,step,upd,hitOk,look,pcid,invPcid,pscInv,ne,empty]

private theorem rewalk {b t s} (h : Ready b t s)
    (empty : ∀ k key, s.psc (pcid s) k key = none) :
    (walkFrom s (dataVA t)).1 = some (dataLeaf t) := by
  simp only [walkFrom,X86.start,empty,h.live.activeRoot]
  exact data_walk (Bool.and_eq_true_iff.mp h.live.certified).1 t 3 (by decide) s.mem h.live.tables

private theorem encoded (t : Tenant) (d : Bool) :
    let f := enc (dataLeaf t) d
    uBit f = true ∧ wBit f = true ∧ pkOf f = 0 ∧ fr f = dataPA t := by
  cases t <;> cases d <;> decide +kernel

private theorem refill {b t s} (r : Ready b t s) (key : s.pkru % 2 = 0)
    (miss : hitOk s (dataVA t) false = false)
    (cold : ∀ k a, s.psc (pcid s) k a = none) :
    Guest.Low.Hit t (translated s (dataVA t) false) := by
  have lo : dataVA t < KBASE := by cases t <;> decide
  have permit : allowed s false true true 0 = true := by simp [allowed,r.user,key]
  let d := dBit ((walkFrom s (dataVA t)).2.2 (dataLeaf t).addr)
  let f := enc (dataLeaf t) d
  have installed : (xlate s (dataVA t) false).2.1 (pcid s) (vpn (dataVA t)) = some f := by
    have ok : allowed s false (dataLeaf t).w (dataLeaf t).u (dataLeaf t).pk = true := permit
    simp only [xlate,ite_eq_right (Nat.not_le.mpr lo),miss,Bool.false_eq_true,ite_false,
      xmiss,rewalk r cold,ok,ite_true,show (dataLeaf t).g = false from rfl,true_and,Bool.false_or]
    rfl
  obtain ⟨hu,hw,hk,hf⟩ := encoded t d
  refine ⟨r.user,f,?_,?_,hf⟩
  · change look (xlate s (dataVA t) false).2.1 (pcid s) (vpn (dataVA t)) = _
    rw [look,installed]
  · change allowed s false (wBit (enc (dataLeaf t) d)) (uBit (enc (dataLeaf t) d))
      (pkOf (enc (dataLeaf t) d)) = true
    rw [hu,hw,hk]; exact permit

private theorem globals {b t s} (r : Ready b t s) (va : Nat) (wr : Bool) :
    (xlate s va wr).2.1 GTAG = s.tlb GTAG := by
  unfold xlate
  split
  · rfl
  split
  · rfl
  cases hw : (walkFrom s va).1 with
  | none => simp only [xmiss,hw]
  | some L =>
    simp only [xmiss,hw]
    split
    · next ok =>
      have user : L.u = true := by cases hu : L.u <;> simp_all [allowed,r.user]
      have ng := (walkFrom_image r.live r.psc va L hw user).noGlobal
      have ne : GTAG ≠ pcid s := by unfold GTAG pcid; omega
      funext v
      simp only [ng,Bool.false_eq_true,ite_false,ne,false_and]
    · rfl

private theorem mixed_state {b t s} (r : Ready b t s) (ops : List DataOp)
    (low : LowTrace ops s) :
    (mixed ops s).tlb GTAG = s.tlb GTAG ∧ (mixed ops s).pkru = s.pkru := by
  induction ops generalizing s with
  | nil => exact ⟨rfl,rfl⟩
  | cons op rest ih =>
    obtain ⟨g,p⟩ := ih (Ready.dataOp r op low.1) low.2
    refine ⟨g.trans ?_,p.trans ?_⟩
    · have unchanged {va wr result} (eq : xlate s va wr = result) : result.2.1 GTAG = s.tlb GTAG :=
        eq ▸ globals r va wr
      cases op <;> simp only [DataOp.insn,step] <;> split <;> rename_i eq <;> exact unchanged eq
    · cases op <;> simp only [DataOp.insn,step] <;> split <;> rfl

/-- Flush the returning PCID, then perform one read translation of the
payload page. This is an explicit resume policy, not a claim that the
assembly has issued a prefetch. -/
def restart (b : ByteArray) (t : Tenant) (s : X86.MSt) :=
  translated (BootByteWalk.selectRoot b t s) (dataVA t) false

theorem after_peer {b t s} (r : Ready b (peer t) s) (ops : List DataOp)
    (low : LowTrace ops s) (key : s.pkru % 2 = 0)
    (empty : s.tlb GTAG (vpn (dataVA t)) = none) :
    let m := restart b t (mixed ops s)
    Guest.Low.Hit t m ∧ ∀ p, privateByte t p → m.mem p = s.mem p := by
  have post := Ready.mixed r ops low
  obtain ⟨gs,pk⟩ := mixed_state r ops low
  obtain ⟨miss,cold⟩ := cleared post t (by rw [gs]; exact empty)
  have sw := switched post t
  have key' : (BootByteWalk.selectRoot b t (mixed ops s)).pkru % 2 = 0 := by
    change (mixed ops s).pkru % 2 = 0; rw [pk]; exact key
  refine ⟨refill sw key' miss cold,?_⟩
  intro p hp
  have hp' : privateByte (peer (peer t)) p := by cases t <;> exact hp
  exact (xlate_private sw.live sw.psc (dataVA t) p false hp).trans (mixed_peer r ops low p hp')

/-- A round trip through a peer's actual memory operations, with flushing
root writes at both boundaries. Caller-provided register operands are
explicit; the supervisor loads CR3 through the designated register. -/
def away (b : ByteArray) (t : Tenant) (s : X86.MSt) := BootByteWalk.selectRoot b (peer t) s

def round (b : ByteArray) (t : Tenant) (ops : List DataOp) (s : X86.MSt) :=
  restart b t (mixed ops (away b t s))

structure Admitted (b : ByteArray) (t : Tenant) (s : X86.MSt) : Prop where
  ready : Ready b t s
  key : s.pkru % 2 = 0
  empty : s.tlb GTAG (vpn (dataVA t)) = none

theorem Admitted.initial {b : ByteArray} (cert : accept b = true) (t : Tenant) :
    Admitted b t (initial b t) := ⟨Ready.initial cert t,rfl,rfl⟩

private theorem global_switch {b t s} (r : Ready b t s) (j : Tenant) :
    (BootByteWalk.selectRoot b j s).tlb GTAG = s.tlb GTAG := by
  have ne : GTAG ≠ jobCR3 b j % 2^63 % 4096 := by rw [cr r]; cases j <;> decide
  funext v
  simp only [BootByteWalk.selectRoot,step,upd,ite_true]
  split
  · rfl
  · exact ite_eq_right ne

theorem round_spec {b t s} (h : Admitted b t s) (ops : List DataOp)
    (low : LowTrace ops (away b t s)) :
    let m := round b t ops s
    Admitted b t m ∧ Guest.Low.Hit t m ∧ ∀ p, privateByte t p → m.mem p = s.mem p := by
  have peerReady : Ready b (peer t) (away b t s) := switched h.ready _
  have no : (away b t s).tlb GTAG (vpn (dataVA t)) = none := by
    unfold away; rw [global_switch h.ready,h.empty]
  obtain ⟨hit,frame⟩ := after_peer peerReady ops low h.key no
  refine ⟨?_,hit,frame⟩
  have post := Ready.mixed peerReady ops low
  have sw := switched post t
  obtain ⟨g,pk⟩ := mixed_state peerReady ops low
  refine ⟨⟨live_translate sw.live _ _,pscSound_translate sw.psc _ _,
    xlate_safe sw.live sw.psc sw.tlb sw.user _ _,sw.user⟩,?_,?_⟩
  · change (mixed ops (away b t s)).pkru % 2 = 0; rw [pk]; exact h.key
  · unfold round restart translated
    simp only [globals sw,global_switch post,g,no]

theorem payload {b t s} (h : Admitted b t s) (ops : List DataOp)
    (low : LowTrace ops (away b t s)) {n : Nat} (bound : n ≤ 256) :
    Guest.Low.Hit t (round b t ops s) ∧ ∀ j, j < n →
      s.mem (dataPA t + 24 + 8*j) = (round b t ops s).mem (dataPA t + 24 + 8*j) := by
  obtain ⟨_,hit,frame⟩ := round_spec h ops low
  refine ⟨hit, fun j hj => (frame _ ?_).symm⟩
  unfold privateByte dataPA; omega

/-- Construct a timer step in the existing checked guest chain. There is
no post-interrupt cache-hit or per-word equality premise. -/
theorem resume_chain {b x p v n q z k a} (timer : BootPauseChain.Timer b x p v)
    (h : Admitted b .a x.m) (ops : List DataOp) (low : LowTrace ops (away b .a x.m))
    (bound : n ≤ 256)
    (tail : BootPauseChain.Chain b n p (BootGuestReturn.resume v (round b .a ops x.m)) q z k a) :
    BootPauseChain.Chain b n p x q z k (a+1) := by
  obtain ⟨hit,words⟩ := payload h ops low bound
  exact .timer timer hit words tail

/-- The guest input populates its own data page without changing any table.
Choose the normalized checked image for the other physical words. -/
theorem guest_initial {b : ByteArray} (cert : accept b = true) (t : Tenant) :
    Admitted b t (Guest.Low.input b t (imageMem b)).m := by
  let s := (Guest.Low.input b t (imageMem b)).m
  have tables : Tables b s.mem := by
    intro v l hl i hi
    let a := (Sys.KBootPages.root v+l)*4096+i
    have outside : ¬ (dataPA t ≤ a ∧ a < dataPA t + 4096) := by
      cases t <;> cases v <;> simp [a,dataPA,Sys.KBootPages.root] <;> omega
    have eq : s.mem a = imageMem b a := ite_eq_right outside
    rw [eq]; exact imageMem_tables b v l hl i hi
  have root : X86.root s = Sys.KBootPages.root t * 4096 := by
    change Sys.KBootPages.root t * 4096 / 4096 * 4096 = _
    rw [Nat.mul_div_cancel _ (by decide)]
  refine ⟨⟨⟨cert,tables,root⟩,pscSound_cold (fun _ _ => rfl),?_,rfl⟩,rfl,rfl⟩
  constructor
  · intro v e he; cases he
  · intro v e he _
    change (if pcid s = 0 ∧ v = vpn (dataVA t) then some (2^63+dataPA t+6) else none) = some e at he
    split at he
    · cases he; exact .inr (.inl (by cases t <;> decide +kernel))
    · contradiction

/-- Pauses may use an unbounded finite number of peer slices. Every switch
reissues a read translation. No conditions on final data or caches. -/
inductive Rounds (b : ByteArray) (t : Tenant) : X86.MSt → X86.MSt → Prop where
  | one {s} (ops : List DataOp) : LowTrace ops (away b t s) → Rounds b t s (round b t ops s)
  | more {s m} (ops : List DataOp) : Rounds b t s m → LowTrace ops (away b t m) →
      Rounds b t s (round b t ops m)

theorem Rounds.safe {b t s m} (rs : Rounds b t s m) (h : Admitted b t s) :
    Admitted b t m ∧ Guest.Low.Hit t m ∧ ∀ p, privateByte t p → m.mem p = s.mem p := by
  induction rs with
  | one ops low => exact round_spec h ops low
  | more ops _ low ih =>
    obtain ⟨ready,_,frame⟩ := ih
    obtain ⟨post,hit,eq⟩ := round_spec ready ops low
    exact ⟨post,hit,fun p hp => (eq p hp).trans (frame p hp)⟩

/-- The CPU return component supplies just the live registers and flags.
For either tenant, derive the memory part of the guest's actual pause rule
from any positive finite number of flushing peer slices. -/
theorem resumed {b t p n} {x y : XSt} (h : Admitted b t x.m)
    (rs : Rounds b t x.m y.m) (bound : n ≤ 256) (cpu : Guest.Resume.Frame p x y) :
    Guest.Resume.ResumeAt t n p x y := by
  obtain ⟨_,hit,frame⟩ := rs.safe h
  refine ⟨cpu,hit,?_⟩
  intro j hj
  exact (frame _ (by unfold privateByte dataPA; omega)).symm

/-- For either job, bridge actual post-switch execution through to a
receipt, with no post-switch data-hit or input-equality premise. -/
theorem after_switch_return {b t q x y z k}
    (image : PairedService.Input b t q) (entry : Guest.Low.Entry b t q x)
    (h : Admitted b t x.m) (rs : Rounds b t x.m y.m) (cpu : Guest.Resume.Frame 0 x y)
    (tail : Guest.Resume.Trace t q.code.length 0 y Guest.Low.stop z k) :
    PairedService.predict b t = some (Guest.Low.reply z) ∧ k ≤ 95*q.code.length + 60 := by
  have pause := resumed h rs image.len cpu
  exact (Guest.Resume.every_return image entry (.pause pause tail)).2.2

end FormLang.Architecture.BootResumeMemory
