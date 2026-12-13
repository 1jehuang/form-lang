import FormLang.Architecture.PairedImage
import FormLang.Architecture.BootWrappedEntry

/-! Execution slice for the paired SERVICE dispatcher ABI. The envelope fixes
file offset 0x1000 at address 0x100000. Long mode, successful instruction fetch,
ordinary sequential memory and permitted data translations are assumed. -/
namespace FormLang.Architecture.BootCallSite
open Backend.X64 Backend.X64.Dispatch BootPair BootWrapped

structure Site where
  destination : Nat
  callee : Nat
  returnPC : Nat
  reload : Nat
  resumePC : Nat
  donePC : Nat
  deriving DecidableEq

/-- Only the literal addressing modes in this slice and nonnegative signed
32-bit displacements are supported. Reject malformed or partial instructions. -/
def decode (b : ByteArray) : Option Site := do
  guard (b.size == 39)
  guard (b[0]? == some 0xb9)
  guard ((b.extract 5 18).data == #[0x48,0xc1,0xef,3,0x48,0xc1,0xee,3,0x48,0xc1,0xe9,3,0xe8])
  guard ((b.extract 22 26).data == #[0x48,0x8b,4,0x25])
  guard ((b.extract 30 35).data == #[0x48,0x85,0xc0,0x0f,0x84])
  let rel := Sys.KBootPages.le b 18 4
  let addr := Sys.KBootPages.le b 26 4
  let jump := Sys.KBootPages.le b 35 4
  guard (rel < 2^31 && addr < 2^31 && jump < 2^31)
  let ra := 0x100310 + 22
  let resumePC := 0x100310 + 39
  return ⟨Sys.KBootPages.le b 1 4,ra+rel,ra,addr,resumePC,resumePC+jump⟩

def service : Site := ⟨8*result,0x100640,0x100326,8*result,0x100337,0x101044⟩

theorem linked {b : ByteArray} (cert : PairedImage.accept b = true) :
    decode (b.extract 0x1310 0x1337) = some service ∧
    b.extract (service.callee - 0x100000 + 0x1000)
      (0x1640 + Dispatch.expected.length) = ⟨Dispatch.expected.toArray⟩ := by
  obtain ⟨site,fn⟩ := PairedImage.dispatch_site cert
  rw [site]; exact ⟨by decide +kernel,fn⟩

/-- MOV ECX,imm32 and SHR by three of the two job pointers and the result
pointer. The only surviving modeled flags are from the last shift. -/
def arguments (c : Site) (x : XSt) : XSt :=
  { ((x.set 7 (x.r 7 / 8)).set 6 (x.r 6 / 8)).set 1 (c.destination / 8) with
    cf := decide (c.destination / 4 % 2 = 1), zf := decide (c.destination / 8 = 0) }

/-- PUSH the return PC using a temporary source without modifying RAX. -/
def call (a : XSt) (ra : Nat) := (exec1 (.push 0) (a.set 0 ra)).set 0 (a.r 0)

def issue (c : Site) (x : XSt) := call (arguments c x) c.returnPC

private theorem call_step (x : XSt) (ra : Nat) (hit : Low.Hit x.m (x.r RSP - 8) true) :
    let y := call x ra
    y.r RSP = x.r RSP - 8 ∧ (∀ r, r ≠ RSP → y.r r = x.r r) ∧ y.df = x.df ∧
    y.m.mem = X86.upd x.m.mem (x.r RSP - 8) ra ∧ Low.Stable x y := by
  have pr := Low.pushSlot (r := 0) (t := x.set 0 ra) (by decide) hit
  have df := exec1_df (.push 0) (x.set 0 ra)
  unfold call
  generalize exec1 (.push 0) (x.set 0 ra) = v at pr df ⊢
  obtain ⟨rsp,regs,mem,ctx⟩ := pr
  refine ⟨rsp,?_,df,mem,⟨ctx.tlb,ctx.cr3,ctx.cpl,ctx.smap,ctx.ac,ctx.pkru⟩⟩
  intro r hr
  by_cases zero : r = 0 <;> simp [regs r hr,zero]

structure Ready (x : XSt) (i keep : Bool) : Prop where
  current : x.r 7 = token i
  peer : x.r 6 = token (!i)
  tokenArg : x.r 2 = resume i keep
  sp : x.r RSP = stack i + 8
  df : x.df = false
  page : ∀ w, Low.Hit x.m (stack i) w
  cur : Low.Hit x.m (8*slot i) true
  other : Low.Hit x.m (8*slot (!i)) false
  dest : ∀ w, Low.Hit x.m (8*result) w

private theorem arg_values (c : Site) (x : XSt) :
    (arguments c x).r 7 = x.r 7 / 8 ∧ (arguments c x).r 6 = x.r 6 / 8 ∧
    (arguments c x).r 2 = x.r 2 ∧ (arguments c x).r 1 = c.destination / 8 := by
  simp [arguments,XSt.r,XSt.set,X86.upd]
private theorem args_correct {x : XSt} {i keep : Bool} (h : Ready x i keep) :
    abi (Low.view (arguments service x)) i keep := by
  obtain ⟨a,b,c,d⟩ := arg_values service x
  have ptr : service.destination / 8 = result := by decide +kernel
  rw [h.current] at a
  rw [h.peer] at b
  rw [h.tokenArg] at c
  rw [ptr] at d
  exact ⟨a,b,c,d⟩

private theorem issued {x : XSt} {i keep : Bool} (h : Ready x i keep) :
    let u := issue service x
    abi (Low.view u) i keep ∧ u.r RSP = stack i ∧ u.df = false ∧
    u.m.mem = X86.upd x.m.mem (stack i) service.returnPC ∧ Low.Stable x u := by
  have sp : (arguments service x).r RSP - 8 = stack i := by
    change x.r RSP - 8 = _; rw [h.sp]; omega
  have hit : Low.Hit (arguments service x).m ((arguments service x).r RSP - 8) true := by
    rw [sp]; exact h.page true
  have post := call_step (arguments service x) service.returnPC hit
  unfold issue
  generalize call (arguments service x) service.returnPC = v at post ⊢
  obtain ⟨rsp,regs,df,mem,ctx⟩ := post
  rw [sp] at mem rsp
  refine ⟨?_,rsp,df.trans h.df,mem,⟨ctx.tlb,ctx.cr3,ctx.cpl,ctx.smap,ctx.ac,ctx.pkru⟩⟩
  change v.r 7 = slot i ∧ v.r 6 = slot (!i) ∧ v.r 2 = resume i keep ∧ v.r 1 = result
  rw [regs 7 (by decide),regs 6 (by decide),regs 2 (by decide),regs 1 (by decide)]
  exact args_correct h

theorem prepare {x : XSt} {i keep : Bool} (h : Ready x i keep) :
    let u := issue service x
    abi (Low.view u) i keep ∧ Low.WrappedEntry u ∧
    Hardware.SysVLeaf.entry (proj u (UInt64.ofNat service.callee)) ∧
    u.m.mem (u.r RSP) = service.returnPC ∧
    u.m.mem = X86.upd x.m.mem (stack i) service.returnPC ∧
    Low.Hit u.m (8*result) false := by
  obtain ⟨args,sp,df,mem,ctx⟩ := issued h
  dsimp only
  generalize issue service x = u at args sp df mem ctx ⊢
  obtain ⟨e,sv⟩ := entry args sp df (fun w => ctx.hit (h.page w)) (ctx.hit h.cur)
    (ctx.hit h.other) (ctx.hit (h.dest true)) (UInt64.ofNat service.callee)
  exact ⟨args,e,sv,by rw [sp,mem]; simp [X86.upd],mem,ctx.hit (h.dest false)⟩

/-- RET is modeled as in X64Abi: the proof separately justifies translation
of the popped address. Reload `next` from memory and branch on TEST RAX. -/
def reload (c : Site) (z : XSt) :=
  exec1 (.test 0) (exec1 (.ld 0 0) ((exec1 .ret z).set 0 c.reload))

def nextPC (c : Site) (z : XSt) :=
  if (reload c z).zf then c.donePC else c.resumePC

private theorem branch {z : XSt} {c : Site} (hit : Low.Hit z.m c.reload false) :
    (reload c z).r 0 = z.m.mem c.reload ∧
    nextPC c z = if z.m.mem c.reload = 0 then c.donePC else c.resumePC := by
  let a := (exec1 .ret z).set 0 c.reload
  have eq : a.m.reg 0 = c.reload := rfl
  have tr := Low.translate (m := a.m) (a := c.reload) (w := false) hit
  have read : (exec1 (.ld 0 0) a).r 0 = z.m.mem c.reload := by
    simp only [exec1,x86,X86.step,eq,tr]; rfl
  refine ⟨read,?_⟩
  change (if decide ((exec1 (.ld 0 0) a).r 0 = 0) then c.donePC else c.resumePC) = _
  simp only [read,decide_eq_true_eq]

/-- From the loaded ABI arguments to the post-call branch. The result is
read back through the actual post-wrapper translation, not predicted from
RDX. ISA fetch and instruction-cache coherence remain outside the model. -/
theorem execute {b : ByteArray} (cert : PairedImage.accept b = true)
    {x : XSt} {i keep : Bool} (h : Ready x i keep) :
    ∃ c, decode (b.extract 0x1310 0x1337) = some c ∧
      b.extract (c.callee - 0x100000 + 0x1000)
        (0x1640 + Dispatch.expected.length) = ⟨Dispatch.expected.toArray⟩ ∧
      let s := issue c x
      abi (Low.view s) i keep ∧ ∃ z,
        XSteps program 0 s 24 z (7 + ticks (s.m.mem (8*s.r 6)) + 6) ∧
        fetchX program 24 = some .ret ∧ z.m.mem (z.r RSP) = c.returnPC ∧
        Hardware.SysVLeaf.returned (proj s (UInt64.ofNat c.callee))
          (proj (exec1 .ret z) (UInt64.ofNat c.returnPC)) (UInt64.ofNat c.returnPC) ∧
        (reload c z).r 0 = (Low.view z).mem result ∧
        nextPC c z = (if (Low.view z).mem result = 0 then c.donePC else c.resumePC) ∧
        (Low.view z).mem result = BootDispatch.pick (resume i keep) (x.m.mem (8*slot (!i))) := by
  obtain ⟨site,fn⟩ := linked cert
  refine ⟨service,site,fn,?_⟩
  obtain ⟨args,e,sv,ra,mem,read⟩ := prepare h
  dsimp only
  generalize issue service x = s at args e sv ra mem read ⊢
  obtain ⟨z,run,stop,_,_,slotRA,ret,frame,hits⟩ := Low.wrapped e _ sv
  rw [ra] at ret
  have br := branch (c := service) (z := z) (hits _ _ read)
  refine ⟨args,z,run,stop,slotRA.trans ra,ret,br.1,br.2,?_⟩
  have d : s.r 1 = result := args.2.2.2
  have p : s.r 6 = slot (!i) := args.2.1
  have v : s.r 2 = resume i keep := args.2.2.1
  have out : Low.Outside s (8*result) := d ▸ e.destOut
  have ne : 8*slot (!i) ≠ stack i := by cases i <;> decide
  change z.m.mem (8*result) = _
  rw [frame _ out,Low.writes,d,p,v,mem]
  simp only [X86.upd,ite_true,ite_eq_right ne]

end FormLang.Architecture.BootCallSite
