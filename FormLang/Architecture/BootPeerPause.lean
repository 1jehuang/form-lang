import FormLang.Architecture.BootResumeMemory

/-! Linked timer delivery and delayed guest return for job B. The supervisor
cache witness starts cold at B's own root. It does not assume A's cached
translations survive a flushing MOV CR3, or that B is ever scheduled. -/
namespace FormLang.Architecture.BootPeerPause
open Backend.X64 BootInterrupt BootRestore BootGuestReturn BootPair BootWrapped
open Sys.X86Trap (St canonical cpl)

private def rootB := Sys.KBootPages.root .b * 4096

private def cold (m : Nat → Nat) (cr : Nat) : X86.MSt where
  reg := fun _ => 0
  mem := m
  cr3 := cr
  tlb := fun _ _ => none
  btb := fun _ => none
  specCtrl := 0

private def warm (m : Nat → Nat) (cr : Nat) : XSt :=
  {m := [8*slot false,8*slot true,8*result,stack true].foldl
    (fun s a => BootCacheLive.translated s a true) (cold m cr)}

def prepare (b : ByteArray) := warm (BootCacheWalk.byteImageMem b) (Sys.KBootPages.jobCR3 b .b)

/-- Expose only the three table words used by the supervisor large-page walk. -/
private def expose (m : Nat → Nat) := X86.upd
  (X86.upd (X86.upd m rootB (rootB+4096+7)) (rootB+4096) (rootB+8192+7))
  (rootB+8192) 131

private theorem image {b : ByteArray} (cert : PairedImage.accept b = true) :
    prepare b = warm (expose (BootCacheWalk.byteImageMem b)) rootB := by
  have ok := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp cert).1).1
  have page := (Bool.and_eq_true_iff.mp ok).1
  have word (l) (hl : l < 3) := (BootCacheWalk.byteImageMem_realizes b .b l (by omega) 0
    (by decide)).trans (Sys.KBootPages.checked page .b l (by omega) 0 (by decide))
  simp only [Sys.KBootPages.accept,Bool.and_eq_true,List.all_eq_true,beq_iff_eq] at ok
  rw [prepare,ok.2 .b (by simp)]
  apply congrArg (fun m => warm m rootB)
  funext a
  unfold expose X86.upd
  split
  · subst a; exact word 2 (by decide)
  split
  · subst a; exact word 1 (by decide)
  split
  · subst a; exact word 0 (by decide)
  rfl

private def entry (a : Nat) := X86.enc
  ⟨a / 4096 * 4096,true,false,false,rootB+8192,false,0⟩ true

private def marked (m : Nat → Nat) := X86.upd
  (X86.upd (X86.upd m rootB (rootB+4096+39)) (rootB+4096) (rootB+8192+39))
  (rootB+8192) 227

private def state (m : Nat → Nat) (t : BootImageEntry.Cache) :=
  {cold m rootB with tlb := t}

private def fill (t : BootImageEntry.Cache) (a : Nat) := fun q v =>
  if q = 0 ∧ v = X86.vpn a then some (entry a) else t q v

open X86 in
private theorem request (m : Nat → Nat) (t : BootImageEntry.Cache) (w : Bool)
    (a : Nat) (lo : a < 2^21) (miss : look t 0 (vpn a) = none) :
    let s := state (if w then marked m else expose m) t
    BootCacheLive.translated s a true = state (marked m) (fill t a) := by
  intro s
  have walk : walkFrom s a = (some (⟨a/4096*4096,true,false,false,rootB+8192,false,0⟩ : Leaf),3,
      upd (upd (upd s.mem rootB (rootB+4096+39)) (rootB+4096) (rootB+8192+39))
        (rootB+8192) (if w then 227 else 163)) := by
    have cr : X86.root s = rootB := by change rootB / 4096 * 4096 = rootB; decide
    change walkL a 3 (X86.root s) true true false s.mem = _
    rw [cr]
    have i3 : idx a 3 = 0 := by unfold idx; omega
    have i2 : idx a 2 = 0 := by unfold idx; omega
    have i1 : idx a 1 = 0 := by unfold idx; omega
    have tab : s.mem rootB = rootB+4096+(if w then 39 else 7) ∧
        s.mem (rootB+4096) = rootB+8192+(if w then 39 else 7) ∧
        s.mem (rootB+8192) = (if w then 227 else 131) := by
      cases w <;> simp [s,state,cold,expose,marked,upd]
    obtain ⟨r,p,d⟩ := tab
    cases w <;> simp only [Bool.false_eq_true,ite_false,ite_true] at r p d ⊢
    all_goals
      simp only [walkL,i3,i2,i1,Nat.add_zero,r,p,d,
        X86.upd,ite_eq_right (show rootB+4096 ≠ rootB by omega),
        ite_eq_right (show rootB+8192 ≠ rootB by omega),
        ite_eq_right (show rootB+8192 ≠ rootB+4096 by omega),
        Nat.mod_eq_of_lt lo, Bool.false_eq_true, and_false,ite_false,ite_true,true_or,and_true,
        show nextBase (rootB+4096+7) = rootB+4096 by decide,
        show nextBase (rootB+8192+7) = rootB+8192 by decide,
        show nextBase (rootB+4096+39) = rootB+4096 by decide,
        show nextBase (rootB+8192+39) = rootB+8192 by decide,
        show psBit (rootB+4096+7) = false by decide,
        show psBit (rootB+4096+39) = false by decide,
        show psBit (rootB+8192+7) = false by decide,
        show psBit (rootB+8192+39) = false by decide,
        show psBit 131 = true by decide, show psBit 227 = true by decide,
        show 131 % 2^52 / 2^(12+9*(0+1)) = 0 by decide,
        Nat.zero_mul,Nat.zero_add]
      rfl
  have off : hitOk s a true = false := by
    have pc : pcid s = 0 := by change rootB % 4096 = 0; decide
    simp only [hitOk,pc,show s.tlb = t from rfl,miss]
  simp only [BootCacheLive.translated,xlate,ite_eq_right (show ¬ KBASE ≤ a by unfold KBASE; omega),
    off,Bool.false_eq_true,ite_false,xmiss,walk,show allowed s true true false 0 = true by rfl,
    ite_true,Bool.true_or]
  have mem : upd (upd (upd (upd s.mem rootB (rootB+4096+39)) (rootB+4096) (rootB+8192+39))
        (rootB+8192) (if w then 227 else 163)) (rootB+8192) 227 = marked m := by
    funext j
    by_cases h : j = rootB+8192
    · simp [upd,h,marked]
    by_cases k : j = rootB+4096
    · simp [upd,k,marked]
    by_cases l : j = rootB
    · simp [upd,l,marked]
    cases w <;> simp [s,state,cold,expose,marked,upd,h,k,l]
  have pc : pcid s = 0 := by change rootB % 4096 = 0; decide
  have read (f : Nat → Nat) (a v : Nat) : upd f a v a = v := ite_eq_left rfl
  rw [pc,read]
  cases w <;> simp only [Bool.false_eq_true,ite_true,ite_false] at mem ⊢
  all_goals rw [← mem]; rfl

private def t0 : BootImageEntry.Cache := fun _ _ => none
private def t1 := fill t0 (8*slot false)
private def t2 := fill t1 (8*slot true)
private def t3 := fill t2 (8*result)
private def t4 := fill t3 (stack true)

private theorem warmed (m : Nat → Nat) :
    (warm (expose m) rootB).m = state (marked m) t4 := by
  have h₁ := request m t0 false (8*slot false) (by decide) (by decide +kernel)
  have h₂ := request m t1 true (8*slot true) (by decide) (by decide +kernel)
  have h₃ := request m t2 true (8*result) (by decide) (by decide +kernel)
  have h₄ := request m t3 true (stack true) (by decide) (by decide +kernel)
  simp only [Bool.false_eq_true,ite_true,ite_false] at h₁ h₂ h₃ h₄
  simp only [warm,List.foldl_cons,List.foldl_nil]
  rw [show cold (expose m) rootB = state (expose m) t0 from rfl,h₁]
  simp only [t4,t3,t2,t1] at h₂ h₃ h₄ ⊢
  rw [h₂,h₃,h₄]

private def Cached (a : Nat) :=
  X86.look t4 0 (X86.vpn a) = some (entry a) ∧ a < X86.KBASE ∧
  X86.wBit (entry a) = true ∧ X86.uBit (entry a) = false ∧
  X86.dBit (entry a) = true ∧ X86.fr (entry a) + a % 4096 = a

private theorem hit {a : Nat} (h : Cached a) (m : Nat → Nat) (w : Bool) :
    Dispatch.Low.Hit (state m t4) a w := by
  obtain ⟨lookup,lo,write,user,dirty,frame⟩ := h
  have pc : X86.pcid (state m t4) = 0 := by change rootB % 4096 = 0; decide
  refine ⟨lo,entry a,?_,?_,?_,frame⟩
  · rw [pc]; exact lookup
  · simp [dirty]
  · rw [write,user]; cases w <;> rfl

/-- A live supervisor state immediately before delivery. The two job-record
operands are actual memory reads, not fields supplied by the gate. -/
structure Live (b : ByteArray) (s : XSt) : Prop extends Context s true where
  activeRoot : s.m.cr3 = Sys.KBootPages.jobCR3 b .b
  self : s.m.mem (token true) = token true
  root : s.m.mem (token true+8) = s.m.cr3
  peer : s.m.mem (token true+16) = token false

theorem admitted {b : ByteArray} (cert : PairedImage.accept b = true) : Live b (prepare b) := by
  rw [image cert]
  have eq := warmed (BootCacheWalk.byteImageMem b)
  have cr : Sys.KBootPages.jobCR3 b .b = rootB := by
    have ok := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp cert).1).1
    simp only [Sys.KBootPages.accept,Bool.and_eq_true,List.all_eq_true,beq_iff_eq] at ok
    exact ok.2 .b (by simp)
  have init := PairedImage.initialization cert (fun _ => 0)
  refine ⟨⟨?_,?_,?_⟩,?_,?_,?_,?_⟩
  · intro w; rw [eq]; apply hit; unfold Cached; decide +kernel
  · intro i w; rw [eq]; apply hit; cases i <;> unfold Cached <;> decide +kernel
  · intro w; rw [eq]; apply hit; unfold Cached; decide +kernel
  · rw [eq]; exact cr.symm
  · rw [eq]; exact init.1 true
  · rw [eq]; exact cr
  · rw [eq]; exact init.2 true

private theorem incoming {b s} (live : Live b s) (t : Trap) :
    Incoming (install s true t) true := by
  have off : frame true = 0x116f50 := by decide
  refine ⟨⟨live.stackPage,live.jobs,live.resultPage⟩,rfl,?_,rfl,?_,?_⟩
  · simp [install,XSt.r,X86.upd,current,off,token]
  · exact (show (install s true t).m.mem (token true+8) = s.m.mem (token true+8) by
      simp [install,current,off,token]).trans live.root
  · exact (show (install s true t).m.mem (token true+16) = s.m.mem (token true+16) by
      simp [install,current,off,token]).trans live.peer

/-- The saved vector takes the timer path, with a live B slot. -/
structure TimerEntry (irq : XSt) : Prop extends Incoming irq true where
  live : irq.m.mem (8*slot true) = token true
  vector : irq.m.mem (irq.r RSP) = 32

theorem TimerEntry.route_timer {irq} (e : TimerEntry irq) :
    route ((save irq).set 3 ((save irq).m.mem current)) = .timer := by
  have saved := save_correct e.toIncoming
  have vector : (save irq).m.mem (frame true + 120) = 32 := by
    simpa only [Nat.add_zero] using (saved.fields 0).trans (by simpa using e.vector)
  generalize save irq = y at saved vector ⊢
  change (if y.m.mem (y.r RSP+120) = 32 then Route.timer else Route.synchronous) = Route.timer
  rw [saved.sp,vector,ite_eq_left rfl]

/-- The handler passes the CR3 guard, supplies A as peer and leaves the B
slot live up to the dispatcher. This does not assert that B will be kept. -/
theorem TimerEntry.ready {irq} (e : TimerEntry irq) (trace service : Hook) :
    ∃ y, handler trace service irq = some y ∧ BootCallSite.Ready y true (decision irq true) ∧
      y.m.mem (8*slot true) = token true := by
  obtain ⟨y,run,ready,slots⟩ := to_call e.toIncoming trace service
  exact ⟨y,run,ready,(slots true).trans e.live⟩

/-- The peer resume site, hardware IDT entry, stub, save and linked restore.
As with the first job, the interval constrains work while B is suspended,
not the scheduler's choice of whether or when to return. -/
theorem interrupted {b : ByteArray} (cert : PairedImage.accept b = true)
    {s : XSt} (live : Live b s) (u : St) (gf : Nat → Nat) (cs : u.cs = 0x23)
    (ip : canonical u.rip) :
    ∃ r irq, BootTSS.resumeAt b (token true) = some r ∧ r.root = s.m.cr3 ∧
      BootIDT.invoke b 32 false s true (BootTSS.setStack r u) gf = some irq ∧
      TimerEntry irq ∧
      ∀ z, Interval true (save irq) z → ∀ scratch,
      ∃ v, execute b (view z true scratch) = some v ∧ (∀ j ∈ regs, v.gpr j = u.gpr j) ∧
        v.rip = u.rip ∧ v.cs = u.cs ∧ v.rflags = u.rflags ∧ v.rsp = u.rsp ∧ v.ss = u.ss ∧ cpl v = 3 := by
  have selected := BootTSS.selected cert true
  let x := install s true (BootGate.trap .timer u gf)
  have en : Incoming x true := incoming live _
  have timer : TimerEntry x := by
    have off : frame true = 0x116f50 := by decide
    refine ⟨en,?_,?_⟩
    · exact (show x.m.mem (8*slot true) = s.m.mem (token true) by
        simp [x,install,slot,current,off,token]).trans live.self
    · simp [x,install,BootGate.trap,BootGate.vector,XSt.r,X86.upd,current,off]
  refine ⟨_,x,selected,live.activeRoot.symm,?_,timer,?_⟩
  · exact (BootIDT.delivers cert .timer s true (BootTSS.setStack (BootTSS.planned b true) u) gf).trans
      (BootGate.run_correct (i := true) (u := BootTSS.setStack (BootTSS.planned b true) u)
        cert cs (BootTSS.stack cert selected u).1 s .timer gf)
  intro z interval scratch
  have fields : x.m.mem (x.r RSP+16) = u.rip ∧ x.m.mem (x.r RSP+32) = u.rflags ∧
      x.m.mem (x.r RSP+40) = 8*u.rsp ∧ x.m.mem (x.r RSP+48) = u.ss := by
    have off : frame true = 0x116f50 := by decide
    simp [x,install,BootGate.trap,XSt.r,X86.upd,current,off]
  obtain ⟨ri,fl,sp,ss⟩ := fields
  obtain ⟨v,done,gr,p,c,f,t,q,priv⟩ := delayed cert (save_correct en) interval.retained scratch
    (by rw [ri]; exact ip) en.cs (by rw [sp]; simp)
  refine ⟨v,done,?_,p.trans ri,c.trans cs.symm,f.trans fl,by rw [sp] at t; omega,q.trans ss,priv⟩
  intro j hj
  have ne : j ≠ RSP := (by decide : ∀ k ∈ regs, k ≠ RSP) j hj
  exact (gr j hj).trans (ite_eq_right ne)

open Guest Guest.Resume

private theorem canonical_pc (p : Nat) : canonical (address p) := by
  have small : (Invoke.program.map blen).sum < 4096 := by decide +kernel
  have le : bpos Invoke.program (7+p) ≤ (Invoke.program.map blen).sum := by
    have h := List.take_append_drop (7+p) Invoke.program
    have sum := congrArg (fun l => (l.map blen).sum) h
    simp only [List.map_append,List.sum_append] at sum
    unfold bpos; omega
  left; unfold address; omega

private theorem restored {u v : St} {x : XSt} {p : Nat} (start : AtPC u x p)
    (gr : ∀ r ∈ regs, v.gpr r = u.gpr r) (fl : v.rflags = u.rflags)
    (sp : v.rsp = u.rsp) (m : X86.MSt) :
    (BootGuestReturn.resume v m).r RSP = x.r RSP ∧ Frame p x (BootGuestReturn.resume v m) := by
  have check : ∀ k : Fin 68, ∀ r ∈ live (Int.ofNat k.val), r ∈ regs := by decide +kernel
  obtain ⟨_,_,hp,rsp,reg,cf,zf⟩ := start
  refine ⟨?_,?_,?_,?_⟩
  · change 8*v.rsp = _; rw [sp,rsp]
  · intro r hr
    have saved := check ⟨p,hp⟩ r hr
    have ne : r ≠ RSP := (by decide : ∀ j ∈ regs, j ≠ RSP) r saved
    exact (reg r saved).symm.trans ((gr r saved).symm.trans (ite_eq_right ne).symm)
  · intro _; simp only [BootGuestReturn.resume,fl,cf]
  · intro _; simp only [BootGuestReturn.resume,fl,zf]

/-- Both the timer stub and save instructions come from the accepted image.
The resumed instruction is decoded at the actual restored byte RIP. -/
def LinkedPause (b : ByteArray) (s : XSt) (u : St) (gf : Nat → Nat) (p : Nat)
    (post : St → Prop) : Prop :=
  BootGate.decode (b.extract 0x1223 0x1310) 0x100223 = some (32,0x100239) ∧
  encodeAll (regs.map .push) = .ok ((b.extract 0x1223 0x1310).extract 35 58) ∧
  ∃ r irq, BootTSS.resumeAt b (token true) = some r ∧ r.root = s.m.cr3 ∧
    BootIDT.invoke b 32 false s true (BootTSS.setStack r u) gf = some irq ∧
    TimerEntry irq ∧
    ∀ z, Interval true (save irq) z → ∀ scratch,
    ∃ v i, execute b (view z true scratch) = some v ∧ v.rip = address p ∧ cpl v = 3 ∧
      fetchX guestProgram p = some i ∧
      Backend.X64.dec (((b.extract 0x19050 (0x19050+370)).data.toList.map UInt8.toNat).drop
        (v.rip - 0x200050)) = some (withRel (relAt Invoke.program (7+p) i) i,blen i) ∧ post v

private theorem linked {b s u x p} (cert : PairedImage.accept b = true)
    (h : Live b s) (start : AtPC u x p) (gf : Nat → Nat) {post : St → Prop}
    (ok : ∀ v, (∀ m, (BootGuestReturn.resume v m).r RSP = x.r RSP ∧
      Frame p x (BootGuestReturn.resume v m)) → post v) : LinkedPause b s u gf p post := by
  have ip : canonical u.rip := start.1.symm ▸ canonical_pc p
  obtain ⟨r,irq,sel,root,gate,en,ret⟩ := interrupted cert h u gf start.2.1 ip
  obtain ⟨i,fetch,decode⟩ := instruction cert p start.2.2.1
  refine ⟨BootGate.linked cert .timer,(saved_bytes cert).1,r,irq,sel,root,gate,en,?_⟩
  intro z interval scratch
  obtain ⟨v,run,g,rip,_,fl,sp,_,priv⟩ := ret z interval scratch
  have pc := rip.trans start.1
  exact ⟨v,i,run,pc,priv,fetch,by rw [pc]; exact decode,ok v (restored start g fl sp)⟩

/-- B analogue of `BootGuestReturn.pause_trace`, also usable for a later
supervisor snapshot that still satisfies `Live`. -/
theorem pause_trace {b s u x p} (cert : PairedImage.accept b = true)
    (h : Live b s) (start : AtPC u x p) (gf : Nat → Nat) :
    LinkedPause b s u gf p fun v => ∀ (m : X86.MSt) n, Guest.Low.Hit .b m →
      (∀ j, j < n → x.m.mem (Placement.dataPA .b + 24 + 8*j) =
        m.mem (Placement.dataPA .b + 24 + 8*j)) →
      (BootGuestReturn.resume v m).r RSP = x.r RSP ∧
        Guest.Resume.Trace .b n p x p (BootGuestReturn.resume v m) 0 := by
  apply linked cert h start gf
  intro v same m n hit words
  exact ⟨(same m).1,.pause ⟨(same m).2,hit,words⟩ .refl⟩

/-- Concrete supervisor witness and user-memory support. The two projections
are separate: `Interval` constrains supervisor work and `Rounds` describes
flushing switches and peer data operations, not an integrated scheduler. -/
theorem admitted_pause {b u x p} (cert : PairedImage.accept b = true)
    (start : AtPC u x p) (gf : Nat → Nat) (user : BootResumeMemory.Admitted b .b x.m) :
    LinkedPause b (prepare b) u gf p fun v => ∀ (m : X86.MSt) n,
      BootResumeMemory.Rounds b .b x.m m → n ≤ 256 →
      (BootGuestReturn.resume v m).r RSP = x.r RSP ∧
        Guest.Resume.Trace .b n p x p (BootGuestReturn.resume v m) 0 := by
  apply linked cert (admitted cert) start gf
  intro v same m n rs bound
  obtain ⟨_,hit,frame⟩ := rs.safe user
  refine ⟨(same m).1,.pause ⟨(same m).2,hit,?_⟩ .refl⟩
  intro j hj
  exact (frame _ (by unfold Sys.KBootPages.privateByte Placement.dataPA; omega)).symm

end FormLang.Architecture.BootPeerPause
