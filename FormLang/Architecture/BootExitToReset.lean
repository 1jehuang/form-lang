import FormLang.Architecture.BootSerialAccess
import FormLang.Backend.X64ResetLow

/-! Successful vector-129 path to the first instruction of form_reset.
Stack/data projection only: the serial computation and I/O between CALLs
are erased (they must return and preserve memory, RBX, RSP, DF and the
translation context). No fetch, asynchronous re-entry or UART progress.
RET increments RSP in XSt. We check the popped operand separately. -/
namespace FormLang.Architecture.BootExitToReset
open Backend.X64 Backend.X64.Dispatch BootPair BootWrapped BootInterrupt BootSerialAccess
open BootTSS (tenant)
open Sys.KBootPages (Tenant root privateByte)

variable {x y : XSt} {i : Bool} {k : Nat} {b : ByteArray}

def service : Site := ⟨0x1302,0x10050b,0x100307⟩
def reset : Site := ⟨0x151c,0x100cb0,0x100521⟩

/-- Extra envelope condition: the paired interrupt check ends before the
callee. SUB RSP,8 / MOV RDI,[RBX+24] / SHR RDI,3 / MOV ESI,1024 / CALL. -/
def SetupBytes (b : ByteArray) := span b 0x150b 22 =
  [0x48,0x83,0xec,8,0x48,0x8b,0x7b,24,0x48,0xc1,0xef,3,0xbe,0,4,0,0,0xe8,0x8f,7,0,0]

set_option maxRecDepth 4096 in
theorem sites (p : PairedImage.accept b) (r : Receipt.accept b) (s : SetupBytes b) :
    Linked b ∧ decode 0x1223 service.pc (span b 0x1223 237) = some service ∧
    service.target = 0xff000 + 0x150b ∧ decode 0x150b reset.pc (span b 0x150b 22) = some reset ∧
    b.extract (reset.target - 0xff000) (0x1cb0+100) = ⟨Scrub.resetBytes.toArray⟩ := by
  refine ⟨linked r,?_,rfl,?_,(Scrub.Low.linked p .a (BootImageEntry.prepare b)).1⟩
  · change decode _ _ (b.extract 0x1223 0x1310).data.toList = _
    rw [PairedImage.interrupt_site p]; decide +kernel
  · rw [s]; rfl

/-- Stack-only projection of a returning routine. -/
def invoke (s : Site) (body : XSt → XSt) (t : XSt) :=
  exec1 .ret (body (BootCallSite.call t s.ra))

def digits : Nat → XSt → XSt
  | 0 => id
  | n+1 => digits n ∘ invoke digit id

/-- Space is putc fallthrough, hence no extra return word. -/
def row := invoke ⟨0x13e8,0x101031,0x1003ed⟩ id ∘
  invoke ⟨0x13e1,0x101010,0x1003e6⟩ (digits 16) ∘
  invoke ⟨0x13d8,0x101010,0x1003dd⟩ (digits 16) ∘
  invoke ⟨0x13d0,0x101010,0x1003d5⟩ (digits 16)

def reported (x : XSt) := invoke outer row (caller x)

structure Effect (i : Bool) (x y : XSt) : Prop where
  sp : y.r RSP = x.r RSP
  job : y.r 3 = x.r 3
  df : y.df = x.df
  stable : Low.Stable x y
  rest : ∀ a, a < word i 2 ∨ x.r RSP ≤ a → y.m.mem a = x.m.mem a

def Works (k : Nat) (f : XSt → XSt) := ∀ {i x}, Level x i k → Effect i x (f x)

private theorem noop : Works k id := fun _ =>
  ⟨rfl,rfl,rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,fun _ _ => rfl⟩

private theorem seq {f g} (a : Works k f) (b : Works k g) : Works k (g ∘ f) := by
  intro i x l
  have u := a l
  have v := b (i := i) (x := f x) ⟨by rw [u.sp,l.sp],fun w => u.stable.hit (l.hits w)⟩
  exact ⟨v.sp.trans u.sp,v.job.trans u.job,v.df.trans u.df,u.stable.trans v.stable,
    fun p hp => (v.rest p (by rwa [u.sp])).trans (u.rest p hp)⟩

private theorem registers (l : Level x i k) (hk : k < 3) (s : Site) :
    let t := BootCallSite.call x s.ra
    (∀ q, q ≠ RSP → t.r q = x.r q) ∧ t.df = x.df := by
  have addr : x.r RSP - 8 = word i k := by have := (bounds i hk).2.1; have := l.sp; omega
  have hit : Low.Hit (x.set 0 s.ra).m ((x.set 0 s.ra).r RSP - 8) true := by
    change Low.Hit x.m (x.r RSP - 8) true
    rw [addr]; exact byte_hit hk (l.hits true) 0 (by decide)
  have reg := Low.pushSlot (r := 0) (by decide) hit
  have df := exec1_df (.push 0) (x.set 0 s.ra)
  unfold BootCallSite.call
  generalize exec1 (.push 0) (x.set 0 s.ra) = u at reg df ⊢
  refine ⟨?_,df⟩
  intro q hq
  by_cases zero : q = 0 <;> simp [reg.2.1 q hq,zero]

theorem returns {f} (h : Works (k+1) f) (hk : k < 3) (s : Site) (l : Level x i k) :
    let u := f (BootCallSite.call x s.ra)
    u.m.mem (u.r RSP) = s.ra ∧ Effect i x (invoke s f x) := by
  have p := push l hk s
  have r := registers l hk s
  have v := h p.next
  unfold invoke
  generalize BootCallSite.call x s.ra = y at p v r ⊢
  generalize f y = z at v ⊢
  refine ⟨?_,?_,v.job.trans (r.1 3 (by decide)),v.df.trans r.2,?_,?_⟩
  · change z.m.mem (z.r RSP) = _
    rw [v.sp,v.rest _ (.inr (Nat.le_refl _)),p.readback]
  · change z.r RSP + 8 = _
    rw [v.sp]; exact p.pop
  · have st := p.stable.trans v.stable
    exact ⟨st.tlb,st.cr3,st.cpl,st.smap,st.ac,st.pkru⟩
  · intro a ha
    have lt : y.r RSP + 8 = x.r RSP := p.pop
    have lo : word i 2 ≤ y.r RSP := by rw [p.sp]; unfold BootSerialAccess.word; omega
    change z.m.mem a = _
    rw [v.rest a (by omega),p.store,← p.sp,X86.upd,ite_eq_right (by omega)]

private theorem wrap {f} (hk : k < 3) (h : Works (k+1) f) (s : Site) :
    Works k (invoke s f) := fun l => (returns h hk s l).2

theorem row_works : Works 1 row := by
  have d (n : Nat) : Works 2 (digits n) := by
    induction n with
    | zero => exact noop
    | succ n ih => exact seq (wrap (by decide) noop digit) ih
  intro i x l
  exact seq (seq (seq (wrap (by decide) (d 16) ⟨0x13d0,0x101010,0x1003d5⟩)
    (wrap (by decide) (d 16) ⟨0x13d8,0x101010,0x1003dd⟩))
    (wrap (by decide) (d 16) ⟨0x13e1,0x101010,0x1003e6⟩))
    (wrap (by decide) noop ⟨0x13e8,0x101031,0x1003ed⟩) l

/-- Only the 15 saves and three return slots can be changed. -/
def Outside (i : Bool) (a : Nat) := a < word i 2 ∨ frame i + 120 ≤ a

private theorem saved (h : Incoming x i) : Low.Stable x (caller x) ∧
    ∀ a, Outside i a → (caller x).m.mem a = x.m.mem a := by
  have sp : (cld x).r RSP = frame i + 120 := h.sp
  have hits (k) (hk : k < regs.length) : Low.Hit (cld x).m ((cld x).r RSP - 8*(k+1)) true := by
    rw [sp]; change k < 15 at hk
    rw [show frame i + 120 - 8*(k+1) = frame i + (120 - 8*(k+1)) by omega]
    exact (operand_hits h).2.2 true _ (by omega)
  have bound : 8*regs.length ≤ (cld x).r RSP := by rw [sp]; change 120 ≤ _; omega
  obtain ⟨_,_,rest,ctx⟩ := Low.pushes regs (cld x) (by decide) bound hits
  rw [sp,show 8*regs.length = 120 from rfl,Nat.add_sub_cancel] at rest
  unfold caller save
  generalize execL (regs.map .push) (cld x) = y at ctx rest ⊢
  refine ⟨⟨ctx.tlb,ctx.cr3,ctx.cpl,ctx.smap,ctx.ac,ctx.pkru⟩,fun a ha => rest a ?_⟩
  unfold Outside BootSerialAccess.word BootInterrupt.frame at *; omega

structure AtService (i : Bool) (x y : XSt) : Prop where
  sp : y.r RSP = frame i
  job : y.r 3 = token i
  df : y.df = false
  stable : Low.Stable x y
  rest : ∀ a, Outside i a → y.m.mem a = x.m.mem a

theorem before (h : Incoming x i) : AtService i x (caller x) := by
  obtain ⟨st,rest⟩ := saved h
  have a := save_correct h
  unfold caller at *
  generalize save x = y at *
  exact ⟨a.sp,a.active,a.df,st,rest⟩

private theorem report (h : Incoming x i) : AtService i x (reported x) := by
  have a := before h
  unfold reported
  generalize caller x = y at a ⊢
  have l : Level y i 0 := ⟨a.sp,fun w => a.stable.hit (h.stackPage w)⟩
  have r := (returns row_works (by decide) outer l).2
  generalize invoke outer row y = z at r ⊢
  refine ⟨r.sp.trans a.sp,r.job.trans a.job,r.df.trans a.df,a.stable.trans r.stable,?_⟩
  intro p hp
  apply Eq.trans (r.rest p ?_) (a.rest p hp)
  rw [a.sp]; unfold Outside at hp; omega

/-- Classify an exit after any reporting path that preserves the service boundary. -/
theorem classify_return (h : Incoming x i) (exit : x.m.mem (x.r RSP) = 129)
    (r : AtService i x y) : (classify y).r 2 = 0 ∧ AtService i x (classify y) := by
  have vector : y.m.mem (y.r RSP + 120) = 129 := by
    rw [r.sp,r.rest _ (.inr (Nat.le_refl _)),← h.sp,exit]
  unfold classify charge
  rw [vector]
  exact ⟨rfl,r.sp,r.job,r.df,
    ⟨r.stable.tlb,r.stable.cr3,r.stable.cpl,r.stable.smap,r.stable.ac,r.stable.pkru⟩,r.rest⟩

theorem classify_exit (h : Incoming x i) (exit : x.m.mem (x.r RSP) = 129) :
    route (save x) = .synchronous ∧ (classify (reported x)).r 2 = 0 ∧
    AtService i x (classify (reported x)) := by
  refine ⟨?_,classify_return h exit (report h)⟩
  have s := save_correct h
  unfold route
  generalize save x = y at s ⊢
  rw [s.sp,s.fields 0,Nat.add_zero,exit]; rfl

/-- R14 is temporary addressing scratch for the modeled [RBX+24] load. -/
def arguments (x : XSt) :=
  let t := x.set RSP (x.r RSP - 8)
  let u := exec1 (.ld 7 14) (t.set 14 (t.r 3 + 24))
  let v := ((u.set 14 (x.r 14)).set 7 (u.r 7 / 8)).set 6 1024
  {v with cf := decide (u.r 7 / 4 % 2 = 1), zf := decide (u.r 7 / 8 = 0)}

def setup (x : XSt) := BootCallSite.call (arguments (BootCallSite.call x service.ra)) reset.ra

def entry (x : XSt) := setup (classify (reported x))

private theorem args (hit : Low.Hit x.m (x.r 3+24) false) :
    let a := arguments x
    a.r RSP = x.r RSP - 8 ∧ a.r 3 = x.r 3 ∧ a.df = x.df ∧ Low.Stable x a ∧
    a.m.mem = x.m.mem ∧ a.r 7 = x.m.mem (x.r 3+24) / 8 ∧ a.r 6 = 1024 := by
  let t := x.set RSP (x.r RSP - 8)
  have hit' : Low.Hit t.m (t.r 3+24) false := hit
  unfold arguments
  dsimp only
  rw [Low.load t 7 _ hit']
  exact ⟨rfl,rfl,rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl⟩

structure Ready (i : Bool) (x y : XSt) : Prop where
  sp : y.r RSP = Scrub.Low.stack (tenant i)
  job : y.r 3 = token i
  df : y.df = false
  arg : y.r 7 = x.m.mem (token i + 24) / 8
  count : y.r 6 = 1024
  stable : Low.Stable x y
  ret : y.m.mem (y.r RSP) = 0x100521
  outerRet : y.m.mem (y.r RSP + 16) = 0x100307
  rest : ∀ a, Outside i a → y.m.mem a = x.m.mem a

/-- The service CALL reuses the trace slot. The pad is not a store. The
reset CALL reuses the digit slot. Both pushes have byte hit witnesses. -/
theorem footprint (h : Incoming x i) (s : AtService i x y) :
    let u := BootCallSite.call y service.ra
    let v := arguments u
    Push y u i 0 service ∧ Low.Hit u.m (u.r 3+24) false ∧
    v.r RSP = frame i - 16 ∧ v.m.mem = u.m.mem ∧ Push v (setup y) i 2 reset ∧
    Ready i x (setup y) := by
  have l : Level y i 0 := ⟨s.sp,fun w => s.stable.hit (h.stackPage w)⟩
  have p := push l (by decide) service
  have pr := registers l (by decide) service
  unfold setup
  dsimp only
  generalize BootCallSite.call y service.ra = u at p pr ⊢
  have job := (pr.1 3 (by decide)).trans s.job
  have st := s.stable.trans p.stable
  have hit : Low.Hit u.m (u.r 3+24) false := by
    rw [job]; exact st.hit ((operand_hits h).2.1 false 24 (by decide))
  have a := args hit
  generalize arguments u = v at a ⊢
  obtain ⟨sp,rbx,df,stable,mem,arg,count⟩ := a
  have big : 16 ≤ frame i := by cases i <;> decide
  have usp : u.r RSP + 8 = frame i := p.next.sp
  have level : Level v i 2 := ⟨by omega,fun w => stable.hit (st.hit (h.stackPage w))⟩
  have q := push level (by decide) reset
  have qr := registers level (by decide) reset
  generalize BootCallSite.call v reset.ra = z at q qr ⊢
  have loc : word i 2 = Scrub.Low.stack (tenant i) ∧ word i 2 + 16 = word i 0 ∧
      word i 0 < frame i ∧ token i+24 < word i 2 := by cases i <;> decide
  refine ⟨p,hit,show v.r RSP = frame i - 16 by omega,mem,q,q.sp.trans loc.1,
    (qr.1 3 (by decide)).trans (rbx.trans job),qr.2.trans (df.trans (pr.2.trans s.df)),?_,
    (qr.1 6 (by decide)).trans count,(st.trans stable).trans q.stable,q.readback,?_,?_⟩
  · rw [qr.1 7 (by decide),arg,job,p.store,X86.upd,ite_eq_right (by omega),
      s.rest _ (.inl loc.2.2.2)]
  · rw [q.sp,loc.2.1,q.older 0 (by decide),mem,← p.sp]; exact p.readback
  · intro a ha
    have := s.rest a ha
    unfold Outside at ha
    rw [q.store,mem,p.store,X86.upd,ite_eq_right (by omega),X86.upd,ite_eq_right (by omega),this]

theorem ready (h : Incoming x i) (exit : x.m.mem (x.r RSP) = 129) : Ready i x (entry x) :=
  (footprint h (classify_exit h exit).2.2).2.2.2.2.2

/-- Both jobs, including the peer above the active save (not covered by
`BootTraceSample.Layout.below`). Covers arbitrary unaligned memory keys. -/
theorem Ready.payload (r : Ready i x y) (t : Tenant) (a : Nat) (ha : privateByte t a) :
    y.m.mem a = x.m.mem a ∧ Scrub.Low.byte y a = Scrub.Low.byte x a := by
  have loc : Outside i a ∧ Outside i (cell a) := by
    have gap : (root t+6)*4096 ≤ word i 2 ∨ frame i + 120 ≤ (root t+4)*4096 := by
      cases i <;> cases t <;> decide
    unfold Outside privateByte cell at *; omega
  exact ⟨r.rest _ loc.1,by unfold Scrub.Low.byte; rw [r.rest _ loc.2]⟩

theorem Ready.record (r : Ready i x y) (j : Bool) (d : Nat) (hd : d < 3*4096) :
    y.m.mem (token j+d) = x.m.mem (token j+d) := by
  apply r.rest
  have gap : token j+3*4096 ≤ word i 2 ∨ frame i + 120 ≤ token j := by
    cases i <;> cases j <;> decide
  unfold Outside; omega

theorem Ready.metadata (r : Ready i x y) (j : Bool) (m : BootTraceSample.Metadata x j b) :
    BootTraceSample.Metadata y j b := by
  unfold BootTraceSample.Metadata
  rw [r.record j 24 (by decide),r.record j 32 (by decide)]; exact m

theorem Ready.pointer (r : Ready i x y) (cert : Receipt.accept b)
    (m : BootTraceSample.Metadata x i b) :
    y.m.mem (y.r 3 + 24) = BootTraceSample.physical i ∧
    y.r 7 = y.m.mem (y.r 3 + 24) / 8 ∧ y.r 7 = Scrub.Low.first (tenant i) := by
  have p := (BootTraceSample.metadata_eq cert m).1
  rw [r.job,r.record i 24 (by decide),r.arg,p]
  exact ⟨rfl,rfl,by cases i <;> rfl⟩

/-- Only two additional page hits at IRQ entry, no assumption about the
contents of either private page or the reset call state. -/
def DataHits (x : XSt) (i : Bool) :=
  ∀ n, n < 2 → Low.Hit x.m (BootTraceSample.physical i + 4096*n) true

theorem Ready.call (r : Ready i x y) (h : Incoming x i) (cert : Receipt.accept b)
    (m : BootTraceSample.Metadata x i b) (data : DataHits x i) :
    Scrub.Low.Call (tenant i) y := by
  refine ⟨(r.pointer cert m).2.2,r.count,r.sp,?_,?_⟩
  · intro k hk
    apply r.stable.hit
    apply same_page (data (k/512) (by omega))
    · cases i <;> simp [Scrub.Low.first,BootTSS.tenant,root,X86.KBASE] <;> omega
    · cases i <;> simp [Scrub.Low.first,BootTSS.tenant,root,X86.vpn,BootTraceSample.physical] <;> omega
  · intro a lo hi w
    apply r.stable.hit
    apply same_page (h.stackPage w)
    · cases i <;> simp [Scrub.Low.stack,BootTSS.tenant,root,X86.KBASE] at hi ⊢ <;> omega
    · have range : (Scrub.Low.stack (tenant i) - 48)/4096 = stack i/4096 ∧
          Scrub.Low.stack (tenant i)/4096 = stack i/4096 := by cases i <;> decide
      unfold X86.vpn; omega

/-- Normal return path justified by a canonical sampled exit, not just by
the vector. The logical route and the stack projection are separate. -/
theorem complete (h : Incoming x i) (exit : x.m.mem (x.r RSP) = 129)
    (cert : Receipt.accept b) (m : BootTraceSample.Metadata x i b) (data : DataHits x i)
    {v : Option UInt8} (sample : BootTraceSample.sample x outer.ra =
      Receipt.exitFrame (BootReportHistory.address i) v) :
    Receipt.route (BootTraceSample.sample x outer.ra) Receipt.branches = .valid ∧
    Ready i x (entry x) ∧ Scrub.Low.Call (tenant i) (entry x) := by
  have r := ready h exit
  refine ⟨?_,r,r.call h cert m data⟩
  rw [sample]
  cases v with
  | none => rfl
  | some v =>
    have lt : v.toNat < 2^64 := Nat.lt_trans v.toNat_lt (by decide)
    have bound : ¬255 < v.toNat := by have := v.toNat_lt; omega
    simp [Receipt.exitFrame,Receipt.route,Receipt.branches,Receipt.Test.taken,
      BitVec.lt_def,Nat.mod_eq_of_lt lt,bound]

end FormLang.Architecture.BootExitToReset
