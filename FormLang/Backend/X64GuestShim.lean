import FormLang.Backend.X64GuestLow
import FormLang.Backend.X64StackLow
import FormLang.Sys.X86Trap

/-! Long-mode `.user` ingress only. The profile is an additional check, not
implied by PairedImage.accept. File placement and instruction fetch are external.
INT is a suspension point, not a no-op. The resumed machine must supply the
private memory and translations independently of the interrupt-frame model.
Local profile test (append in this namespace, not a proof by evaluation):
`#eval do return check (← IO.FS.readBinFile ".lake/serverless/paired.elf")` -/
namespace FormLang.Backend.X64.Guest.Shim
open Isa Sys KInvoke KService KBootPages Placement PairedService

def expected : List UInt8 := [
  0xcd,0x80, 0x49,0x8b,0x3c,0x24, 0x49,0x8b,0x54,0x24,8, 0x49,0x8b,0x4c,0x24,16,
  0x48,0x81,0xff,0xff,0,0,0, 0x77,0x2b,
  0x48,0x81,0xfa,0,1,0,0, 0x77,0x22,
  0x48,0x81,0xf9,0,1,0,0, 0x77,0x19,
  0x49,0x8d,0x74,0x24,24, 0x48,0xc1,0xee,3, 0xe8,0x17,0,0,0,
  -- Return path, bad_input, alignment: pinned but not retired here.
  0x49,0x89,4,0x24, 0x49,0x89,0x54,0x24,8, 0xcd,0x81, 0x0f,0x0b,
  0x66,0x2e,0x0f,0x1f,0x84,0,0,0,0,0]

def region (b : ByteArray) := (b.extract 0x19000 0x19050).data.toList
def check (b : ByteArray) := region b == expected

inductive Op where
  | int (vector : Nat)
  | load (dst disp : Nat)
  | cmp (reg imm : Nat)
  | ja (disp : Nat)
  | lea24 | shr3
  | call (disp : Nat)
  | ud2
  deriving DecidableEq

/-- Partial decoder restricted to the addressing modes and positive offsets here. -/
def decode : List Nat → Option (Op × Nat)
  | 0xcd :: v :: _ => some (.int v, 2)
  | 0x49 :: 0x8b :: 0x3c :: 0x24 :: _ => some (.load 7 0, 4)
  | 0x49 :: 0x8b :: 0x54 :: 0x24 :: 8 :: _ => some (.load 2 8, 5)
  | 0x49 :: 0x8b :: 0x4c :: 0x24 :: 16 :: _ => some (.load 1 16, 5)
  | 0x48 :: 0x81 :: m :: a :: b :: 0 :: 0 :: _ =>
      if 0xf8 ≤ m then some (.cmp (m-0xf8) (a+256*b), 7) else none
  | 0x77 :: d :: _ => if d < 128 then some (.ja d, 2) else none
  | 0x49 :: 0x8d :: 0x74 :: 0x24 :: 24 :: _ => some (.lea24, 5)
  | 0x48 :: 0xc1 :: 0xee :: 3 :: _ => some (.shr3, 4)
  | 0xe8 :: d :: 0 :: 0 :: 0 :: _ => some (.call d, 5)
  | 0x0f :: 0x0b :: _ => some (.ud2, 2)
  | _ => none

def fetch (l : List UInt8) (pc : Nat) :=
  if pc < 0x200000 then none else decode ((l.drop (pc - 0x200000)).map UInt8.toNat)

/-- Effective address temporary in the overwritten destination. CALL uses a
private source for PUSH, restoring the architectural register file except RSP. -/
def load (x : XSt) (r d : Nat) := exec1 (.ld r r) (x.set r (x.r 12 + d))
def pushRA (x : XSt) (ra : Nat) : XSt :=
  let z := exec1 (.push 0) (x.set 0 ra)
  {z with m := {z.m with reg := X86.upd x.m.reg RSP (z.r RSP)}}

def cmp (x : XSt) (r k : Nat) : XSt :=
  {x with cf := decide (x.r r < k), zf := decide (x.r r = k)}
def shift (x : XSt) : XSt :=
  {x.set 6 (x.r 6 / 8) with cf := decide (x.r 6 / 4 % 2 = 1), zf := decide (x.r 6 / 8 = 0)}

/-- `p` is the next byte address. No ordinary transition across INT or UD2.
As for exec1, use only with successful translations and in-range arithmetic. -/
def step (p : Nat) (x : XSt) : Op → Option (Nat × XSt)
  | .load r d => some (p, load x r d)
  | .cmp r k => some (p, cmp x r k)
  | .ja d => some (if !x.cf && !x.zf then p+d else p, x)
  | .lea24 => some (p, x.set 6 (x.r 12 + 24))
  | .shr3 => some (p, shift x)
  | .call d => some (p+d, pushRA x p)
  | _ => none

inductive Run (l : List UInt8) : Nat → XSt → Nat → XSt → Nat → Prop where
  | done {p x} : Run l p x p x 0
  | cons {p x i k p' y q z n} : fetch l p = some (i,k) → step (p+k) x i = some (p',y) →
      Run l p' y q z n → Run l p x q z (n+1)

theorem branches (x : XSt) (r k d p : Nat) :
    step p (cmp x r k) (.ja d) = some (if k < x.r r then p+d else p, cmp x r k) := by
  simp [step,cmp]; split <;> split <;> first | rfl | omega

theorem targets {b} (h : check b) :
    fetch (region b) 0x200000 = some (.int 128,2) ∧
    (∀ pc ∈ [0x200017,0x200020,0x200029],
      fetch (region b) pc = some (.ja (0x200044-(pc+2)),2)) ∧
    fetch (region b) 0x200044 = some (.ud2,2) ∧
    fetch (region b) 0x200034 = some (.call 23,5) := by
  rw [show region b = expected from eq_of_beq h]
  refine ⟨rfl,?_,rfl,rfl⟩
  intro pc hpc
  simp at hpc
  rcases hpc with rfl|rfl|rfl <;> rfl

def slotPA (t : Tenant) := (root t + 5) * 4096 + 4088

def Writable (t : Tenant) (m : X86.MSt) : Prop :=
  ∃ f, X86.look m.tlb (X86.pcid m) (X86.vpn 0x204ff8) = some f ∧ X86.dBit f = true ∧
    X86.allowed m true (X86.wBit f) (X86.uBit f) (X86.pkOf f) = true ∧
    X86.fr f = (root t + 5) * 4096

structure Ready (b : ByteArray) (t : Tenant) (x : XSt) : Prop where
  hit : Low.Hit t x.m
  stack : Writable t x.m
  fit : ∀ r, x.r r < W
  df : x.df = false
  data : ∀ j, j < 259 → x.m.mem (dataPA t + 8*j) = entry b (root t+4) j

private def touch (x : XSt) (v p : Nat) : XSt :=
  {x with m := {x.m with psc := X86.fillPsc x.m v, dc := X86.dcAcc x.m v p}}

private def readAt (t : Tenant) (x : XSt) (r d v : Nat) :=
  (touch x (dataVA t+d) (dataPA t+d)).set r v

private theorem read {t x r d v} (h : Low.Hit t (XSt.m x)) (ptr : x.r 12 = dataVA t)
    (hd : d < 4096) (val : x.m.mem (dataPA t+d) = v) :
    load x r d = readAt t x r d v := by
  let s := x.set r (x.r 12 + d)
  have addr : s.m.reg r = dataVA t + d := by change s.r r = _; simp [s,ptr]
  have facts : dataVA t + d < X86.KBASE ∧ X86.vpn (dataVA t + d) = X86.vpn (dataVA t) ∧
      (dataVA t + d) % 4096 = d := by
    cases t <;> simp [dataVA,slot,X86.vpn,X86.KBASE] <;> omega
  have tr : X86.xlate s.m (dataVA t+d) false = (some (dataPA t+d),s.m.tlb,0,x.m.mem) := by
    obtain ⟨_,f,look,perm,fr⟩ := (show Low.Hit t s.m from h)
    simp only [X86.xlate,Nat.not_le.mpr facts.1,ite_false,X86.hitOk,facts.2.1,look,
      Bool.not_false,Bool.true_or,ite_true,Option.getD_some,perm,fr,facts.2.2]; rfl
  change exec1 (.ld r r) s = _
  simp only [exec1,x86,X86.step,addr,tr,val]
  have reg : X86.upd s.m.reg r v = X86.upd x.m.reg r v := by
    funext i; by_cases hi : i = r <;> simp [s,XSt.set,X86.upd,hi]
  rw [reg]; rfl

private theorem push {t x} (h : Writable t (XSt.m x)) (sp0 : x.r RSP = 0x205000) :
    pushRA x 0x200039 =
      let z := (touch x 0x204ff8 (slotPA t)).set RSP 0x204ff8
      {z with m := {z.m with mem := X86.upd x.m.mem (slotPA t) 0x200039}} := by
  let s := (x.set 0 0x200039).set RSP ((x.set 0 0x200039).r RSP - 8)
  have addr : s.m.reg RSP = 0x204ff8 := by
    change s.r RSP = _
    simp [s,show RSP ≠ 0 by decide,sp0]
  have tr : X86.xlate s.m 0x204ff8 true = (some (slotPA t),s.m.tlb,0,x.m.mem) := by
    obtain ⟨f,look,dirty,perm,fr⟩ := (show Writable t s.m from h)
    simp only [X86.xlate,show ¬ X86.KBASE ≤ 0x204ff8 by decide,ite_false,X86.hitOk,look,
      Bool.not_true,Bool.false_or,dirty,ite_true,Option.getD_some,perm,fr]; rfl
  change (let z := x86 (.st RSP 0) s; {z with m := {z.m with reg := X86.upd x.m.reg RSP (z.r RSP)}}) = _
  simp only [x86,X86.step,addr,tr,XSt.r]; rfl

private def args (t : Tenant) (q : Request) (x : XSt) :=
  readAt t (readAt t (readAt t x 7 0 q.input.toNat) 2 8 q.code.length) 1 16 q.code.length

private def beforeCall (x : XSt) :=
  let z := cmp (cmp (cmp x 7 255) 2 256) 1 256
  shift (z.set 6 (z.r 12 + 24))

private theorem guards {x : XSt} (a : x.r 7 ≤ 255) (n : x.r 2 ≤ 256) (g : x.r 1 ≤ 256) :
    Run expected 0x200010 x 0x200050 (pushRA (beforeCall x) 0x200039) 9 := by
  refine .cons (i := .cmp 7 255) (k := 7) rfl rfl ?_
  refine .cons (i := .ja 43) (k := 2) rfl (p' := 0x200019) (y := cmp x 7 255) ?_ ?_
  · rw [branches,ite_eq_right (Nat.not_lt.mpr a)]
  refine .cons (i := .cmp 2 256) (k := 7) rfl rfl ?_
  refine .cons (i := .ja 34) (k := 2) rfl (p' := 0x200022) (y := cmp (cmp x 7 255) 2 256) ?_ ?_
  · rw [branches,ite_eq_right (Nat.not_lt.mpr (show (cmp x 7 255).r 2 ≤ 256 from n))]
  refine .cons (i := .cmp 1 256) (k := 7) rfl rfl ?_
  refine .cons (i := .ja 25) (k := 2) rfl (p' := 0x20002b)
    (y := cmp (cmp (cmp x 7 255) 2 256) 1 256) ?_ ?_
  · rw [branches,ite_eq_right (Nat.not_lt.mpr (show (cmp (cmp x 7 255) 2 256).r 1 ≤ 256 from g))]
  exact .cons (i := .lea24) (k := 5) rfl rfl <|
    .cons (i := .shr3) (k := 4) rfl rfl <| .cons (i := .call 23) (k := 5) rfl rfl .done

/-- R15 is preserved, not zeroed by the shim. Entry after just the GP
normalization records precisely the guest obligations, not a wrapper run. -/
structure Post (b : ByteArray) (t : Tenant) (q : Request) (x y : XSt) : Prop where
  arg : y.r 7 = q.input.toNat
  ptr : y.r 6 = cursor t
  len : y.r 2 = q.code.length
  gas : y.r 1 = q.code.length
  bounds : y.r 7 ≤ 255 ∧ y.r 2 ≤ 256 ∧ y.r 1 ≤ 256
  scaled : 8 * y.r 6 = dataVA t + 24
  saved : ∀ r, r ≠ 7 → r ≠ 6 → r ≠ 2 → r ≠ 1 → r ≠ RSP → y.r r = x.r r
  stack : y.r RSP = 0x204ff8
  direction : y.df = false
  store : y.m.mem = X86.upd x.m.mem (slotPA t) 0x200039
  ret : y.m.mem (slotPA t) = 0x200039
  fit : ∀ r, y.r r < W
  entry : Low.Entry b t q (y.set GP 0)
  stable : Dispatch.Low.Stable x y

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem stage {b t q x} (h : Input b t q) (bytes : check b) (e : Ready b t x)
    (ptr : x.r 12 = dataVA t) (stk : x.r RSP = 0x205000) :
    ∃ y, Run (region b) 0x200002 x 0x200050 y 12 ∧ Post b t q x y := by
  let u := readAt t x 7 0 q.input.toNat
  let v := readAt t u 2 8 q.code.length
  let w := args t q x
  have a := read (r := 7) (d := 0) e.hit ptr (by decide) ((e.data 0 (by decide)).trans h.input)
  have n := read (x := u) (r := 2) (d := 8) (t := t) e.hit ptr (by decide)
    ((e.data 1 (by decide)).trans h.count)
  have g := read (x := v) (r := 1) (d := 16) (t := t) e.hit ptr (by decide)
    ((e.data 2 (by decide)).trans h.gas)
  have small : q.input.toNat ≤ 255 := by have := q.input.toNat_lt; omega
  let z := beforeCall w
  refine ⟨pushRA z 0x200039,?_,?_⟩
  · rw [show region b = expected from eq_of_beq bytes]
    refine .cons (i := .load 7 0) (k := 4) (p' := 0x200006) (y := u) rfl ?_ ?_
    · rw [step,a]
    refine .cons (i := .load 2 8) (k := 5) (p' := 0x20000b) (y := v) rfl ?_ ?_
    · rw [step,n]
    refine .cons (i := .load 1 16) (k := 5) (p' := 0x200010) (y := w) rfl ?_ ?_
    · rw [step,g]; rfl
    exact guards small h.len h.len
  rw [push (x := z) (t := t) e.stack stk]
  let y := (touch z 0x204ff8 (slotPA t)).set RSP 0x204ff8
  have cur : y.r 6 = cursor t := congrArg (fun a => (a+24)/8) ptr
  have keep : ∀ r, r ≠ 7 → r ≠ 6 → r ≠ 2 → r ≠ 1 → r ≠ RSP → y.r r = x.r r := by
    intro r h7 h6 h2 h1 h4
    simp [y,z,w,beforeCall,shift,cmp,args,readAt,touch,XSt.r,XSt.set,X86.upd,h7,h6,h2,h1,h4]
  have fit : ∀ r, y.r r < W := by
    intro r
    by_cases h7 : r = 7
    · subst r; exact Nat.lt_of_le_of_lt small (by decide)
    by_cases h6 : r = 6
    · subst r; rw [cur]; cases t <;> decide
    by_cases h2 : r = 2
    · subst r; exact Nat.lt_of_le_of_lt h.len (by decide)
    by_cases h1 : r = 1
    · subst r; exact Nat.lt_of_le_of_lt h.len (by decide)
    by_cases h4 : r = RSP
    · subst r; exact show 0x204ff8 < W by decide
    rw [keep r h7 h6 h2 h1 h4]; exact e.fit r
  refine ⟨rfl,cur,rfl,rfl,⟨small,h.len,h.len⟩,?_,keep,rfl,e.df,rfl,?_,fit,
    ⟨e.hit,rfl,rfl,cur,rfl,rfl,?_,?_⟩,⟨rfl,rfl,rfl,rfl,rfl,rfl⟩⟩
  · change 8 * y.r 6 = _
    rw [cur]; cases t <;> decide
  · cases t <;> rfl
  · intro r
    change X86.upd y.m.reg GP 0 r < W
    by_cases hr : r = GP
    · rw [X86.upd,ite_eq_left hr]; decide
    rw [X86.upd,ite_eq_right hr]; exact fit r
  · intro j hj
    have lim := h.len
    have ne : dataPA t + 24 + 8*j ≠ slotPA t := by
      cases t <;> simp [slotPA,dataPA,root] <;> omega
    change X86.upd x.m.mem (slotPA t) 0x200039 (dataPA t + 24 + 8*j) = _
    rw [X86.upd,ite_eq_right ne,show dataPA t + 24 + 8*j = dataPA t + 8*(3+j) by omega]
    exact e.data _ (by omega)

/-- Exact condition for the unmodified CALL target to satisfy the body contract. -/
theorem Post.raw {b t q x y} (p : Post b t q x y) : Low.Entry b t q y ↔ x.r GP = 0 := by
  have gp := p.saved GP (by decide) (by decide) (by decide) (by decide) (by decide)
  exact ⟨fun h => gp.symm.trans h.zero, fun h =>
    ⟨p.entry.hit,gp.trans h,p.arg,p.ptr,p.len,p.gas,p.fit,p.entry.payload⟩⟩

/-- Memory/TLB witness independent of the four arguments. The dirty stack
hit is a warm-cache assumption, not a conclusion about TLB population. -/
def cache (b : ByteArray) (t : Tenant) (rest : Nat → Nat) : XSt :=
  let m := (Low.input b t rest).m
  let tlb := fun q v =>
    if q = 0 ∧ v = X86.vpn 0x204ff8 then some (2^63 + (root t+5)*4096 + 70)
    else m.tlb q v
  {m := {m with reg := fun _ => 0, tlb}}

theorem cached (b t rest) : Ready b t (cache b t rest) := by
  refine ⟨⟨rfl,2^63 + dataPA t + 6,?_,?_,?_⟩,
    ⟨2^63 + (root t+5)*4096 + 70,?_,?_,?_,?_⟩,fun _ => show 0 < W by decide,rfl,?_⟩
  all_goals try (simp only [cache, Low.input, X86.look, X86.pcid, X86.allowed]; cases t <;> decide)
  all_goals try (cases t <;> decide)
  · intro j hj
    simp only [cache,Low.input,ite_eq_left (show dataPA t ≤ dataPA t + 8*j ∧
      dataPA t + 8*j < dataPA t + 4096 by omega)]
    rw [show (dataPA t + 8*j - dataPA t) / 8 = j by omega]

theorem mappings {b t q} (h : Input b t q) :
    (∀ d, d < 24 → Walk b (jobCR3 b t / 4096) .read (dataVA t+d) (dataPA t+d)) ∧
    Walk b (jobCR3 b t / 4096) .write 0x204ff8 (slotPA t) ∧
    b.extract 0x19050 (0x19050+370) = ⟨Invoke.expected.toArray⟩ := by
  have pages : KBootPages.accept b := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h.image).1).1
  refine ⟨fun d hd => ?_,?_,(PairedService.linked h.image).1⟩
  · rw [data_walk pages t .read (by omega)]; exact ⟨by decide,rfl⟩
  · rw [stack_walk pages t .write (by rw [frame_bytes]; decide)]; exact ⟨by decide,rfl⟩

open X86Trap

/-- Cross-model projection. Trap RSP counts slots, XSt RSP counts bytes.
Only user GPRs and DF come from the returning frame. CF/ZF are dead until CMP.
The trap model's kernel stack memory is *not* the X86 physical memory. -/
def resume (x : XSt) (s : St) : XSt :=
  let reg := fun r => if r = RSP then 8*s.rsp else if r < 16 then s.gpr r else x.r r
  {x with df := decide (s.rflags / 1024 % 2 = 1), m := {x.m with reg}}

/-- A permitted INT 80h uses the next byte RIP, not the address of INT.
`idt` gives the gate target, `f` abstracts the intervening kernel work. -/
def Yielded (l : List UInt8) (idt gf : Nat → Nat) (f : St → Option St) (s fin : St) : Prop :=
  ∃ v k, fetch l s.rip = some (.int v,k) ∧ v = 128 ∧
    (irqStub allGpr f).run (deliver (idt v) gf {s with rip := s.rip+k}) = some fin

/-- Conditional on an interrupt-gate round trip contract and a resumed user
memory view. No boot dispatch, scheduling, or actual handler correspondence
is proved. R12 and RSP start at the two saved ELF job fields. -/
theorem invoke {b t q x} (h : Input b t q) (bytes : check b) (e : Ready b t x)
    (idt gf : Nat → Nat) (f : St → Option St) (body : KBody 20 [] f) (total : Total f)
    (s : St) (pc : s.rip = 0x200000) (user : cpl s = 3) (room : 20 ≤ s.rsp0)
    (ptr : s.gpr 12 = entry b (root t+6) 2029) (stk : 8*s.rsp = entry b (root t+6) 2046)
    (df : s.rflags / 1024 % 2 = 0) (fit : ∀ r, r < 16 → r ≠ RSP → s.gpr r < W) :
    ∃ fin y, Yielded (region b) idt gf f s fin ∧ fin.rip = 0x200002 ∧ cpl fin = 3 ∧
      Run (region b) fin.rip (resume x fin) 0x200050 y 12 ∧ Post b t q (resume x fin) y ∧
      (Low.Entry b t q y ↔ s.gpr GP = 0) := by
  obtain ⟨fin,run,regs,sp',ip,flags,priv,_⟩ := irq_roundtrip_all f (idt 128) gf body total
    {s with rip := s.rip+2} user (by simp only [pc]; decide) room
  have rip : fin.rip = 0x200002 := ip.trans (by simp only [pc])
  have job := h.job
  simp only [layout,Bool.and_eq_true,beq_iff_eq] at job
  have a : (resume x fin).r 12 = dataVA t :=
    (regs 12 (by decide) (by decide)).trans (ptr.trans job.1.2)
  have st : (resume x fin).r RSP = 0x205000 :=
    (congrArg (fun n => 8*n) sp').trans (stk.trans job.2)
  have ready : Ready b t (resume x fin) := by
    refine ⟨e.hit,e.stack,?_,?_,e.data⟩
    · intro r
      by_cases hr : r = RSP
      · rw [hr,st]; decide
      simp only [resume,XSt.r,ite_eq_right hr]
      split
      · rename_i lt
        rw [regs r lt hr]; exact fit r lt hr
      · exact e.fit r
    · simp [resume,flags,df]
  obtain ⟨y,steps,post⟩ := stage h bytes ready a st
  have gp : (resume x fin).r GP = s.gpr GP := regs GP (by decide) (by decide)
  exact ⟨fin,y,⟨128,2,by rw [pc]; exact (targets bytes).1, rfl,run⟩,rip,priv,rip.symm ▸ steps,
    post,by rw [post.raw,gp]⟩

end FormLang.Backend.X64.Guest.Shim
