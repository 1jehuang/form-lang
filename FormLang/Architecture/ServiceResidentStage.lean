import FormLang.Architecture.ServiceResidentStageCopy
import FormLang.Architecture.ServiceResidentCalls

/-! From the two successful ledger stores to the supervisor ABI. The call
push and all spills use the same memory as the forward copy. In particular
neither the payload nor the return target is supplied afresh at entry. -/
namespace FormLang.Architecture.ServiceResidentStage
open Backend.X64 Sys.KService Sys.KInvoke ServiceResidentWitnessElf
open Scrub.Low (byte)

variable {i : Nat} {q : Request} {x y c : XSt}

def cost (n : Nat) := copyCost n + 10

structure Handoff (q : Request) (x c : XSt) : Prop where
  path : Trace 0x11e6cb x 0x10040f c (cost q.code.length)
  input : ServicePilotNormal.Input resident q c
  sp : c.r RSP = x.r RSP - 8
  ra : c.m.mem (x.r RSP-8) = 0x11e713
  save9 : c.m.mem (x.r RSP+40) = x.r 9 % W64
  save10 : c.m.mem (x.r RSP+24) = 0x11b900/8
  save8 : byte c (x.r RSP+39) = x.r 8 % 256
  frame : ∀ a, 0x11b020 ≤ a → (a < 0x11b900 ∨ 0x11c100 ≤ a) → c.m.mem a = x.m.mem a
  counter : c.m.mem 0x117018 = x.m.mem 0x117018
  bound : cost q.code.length ≤ 1293
  saved : ∀ a, x.r RSP + 48 ≤ a → a < 0x11b900 → c.m.mem a = x.m.mem a
  pointer : c.r 6 = 0x11b900/8
  below : ∀ a, a ≤ 0x117018 → c.m.mem a = x.m.mem a

private def prepared (y : XSt) :=
  let a := Op.exec y 0x11e6ee (.imm32 10 0x11b900)
  let b := Op.exec a 0x11e6f2 (.movzx 7 (.offset 1 9))
  let c := Op.exec b 0x11e6f5 (.mov 2 11)
  let d := Op.exec c 0x11e6f8 (.mov 1 11)
  Op.exec d 0x11e6fc (.shr3 10)

private def finish (y : XSt) :=
  let a := Op.exec y 0x11e701 (.store64 (.offset RSP 40) 9)
  let b := Op.exec a 0x11e704 (.mov 6 10)
  let c := Op.exec b 0x11e709 (.store8 (.offset RSP 39) 8)
  let d := Op.exec c 0x11e70e (.store64 (.offset RSP 24) 10)
  Op.exec d 0x11e713 (.call 0x10040f)

private def issue (y : XSt) := finish (prepared y)

private theorem suffix_run (y : XSt) : Trace 0x11e6e8 y 0x10040f (issue y) 10 :=
  .step sites.base rfl (.step sites.arg rfl (.step sites.len rfl (.step sites.gas rfl
    (.step sites.shr rfl (.step sites.save9 rfl (.step sites.ptr rfl (.step sites.save8 rfl
    (.step sites.save10 rfl (.step sites.call rfl .done)))))))))

private def stores (m : Nat → Nat) (sp r9 r8 : Nat) :=
  let a := X86.upd m (sp+40) (r9 % W64)
  let b := X86.upd a (sp+32) (Isa.putB (a (sp+32)) 7 1 r8)
  X86.upd (X86.upd b (sp+24) (0x11b900/8)) (sp-8) 0x11e713

private theorem prep_view (y : XSt) :
    (prepared y).r 7 = byte y ((y.r 1 + 9)%W64) ∧
    (prepared y).r 2 = y.r 11 ∧ (prepared y).r 1 = y.r 11 ∧
    (prepared y).r 10 = 0x11b900/8 ∧ (prepared y).r RSP = y.r RSP ∧
    (prepared y).r 9 = y.r 9 ∧ (prepared y).r 8 = y.r 8 ∧
    (prepared y).m.mem = y.m.mem := by
  simp [prepared,Op.exec,Addr.eval,exec1,x86_mov,RSP,byte,XSt.r,XSt.set,X86.upd]

private theorem finish_view (y : XSt) :
    (finish y).r 7 = y.r 7 ∧ (finish y).r 2 = y.r 2 ∧ (finish y).r 1 = y.r 1 ∧
    (finish y).r 6 = y.r 10 ∧ (finish y).r RSP = y.r RSP-8 := by
  simp [finish,Op.exec,exec1,RSP]

private theorem finish_memory (y : XSt) :
    let sp := y.r RSP
    let a := X86.upd y.m.mem ((sp+40)%W64) (y.r 9 % W64)
    let p := (sp+39)%W64
    let b := X86.upd a (cell p) (Isa.putB (a (cell p)) (p%8) 1 (y.r 8))
    (finish y).m.mem = X86.upd (X86.upd b ((sp+24)%W64) (y.r 10 % W64)) (sp-8) 0x11e713 := by
  simp [finish,Op.exec,exec1,Addr.eval,RSP]

private theorem memory (h : Ready x) (c : Copied q x y q.code.length) :
    (issue y).m.mem = stores y.m.mem (x.r RSP) (x.r 9) (x.r 8) := by
  obtain ⟨_,_,_,ptr,stack,nine,eight,mem⟩ := prep_view y
  rw [issue,finish_memory,ptr,stack,nine,eight,mem]
  have := h.hi
  have := h.align
  have sp' : y.r RSP = x.r RSP := c.regs _ (by decide) (by decide)
  have fit (k : Nat) (hk : k ≤ 40) : (y.r RSP + k) % W64 = y.r RSP+k := Nat.mod_eq_of_lt (by unfold W64; omega)
  simp only [fit 40 (by decide),fit 39 (by decide),fit 24 (by decide)]
  rw [
    show cell (y.r RSP+39) = y.r RSP+32 by unfold cell; omega,
    show (y.r RSP+39)%8 = 7 by omega,
    c.regs 9 (by decide) (by decide),c.regs 8 (by decide) (by decide),sp']
  rfl

private theorem byte_write (w v : Nat) : Isa.getB (Isa.putB w 7 1 v) 7 1 = v%256 := by
  simp only [Isa.getB,Isa.putB]
  omega

private theorem arguments (h : Paid i q x) (c : Copied q x y q.code.length) :
    (issue y).r 7 = q.input.toNat ∧ (issue y).r 2 = q.code.length ∧
    (issue y).r 1 = q.code.length ∧ (issue y).r 6 = 0x11b900/8 ∧
    (issue y).r RSP = x.r RSP - 8 := by
  have len := (c.regs 11 (by decide) (by decide)).trans h.len
  obtain ⟨arg,r2,r1,r10,stack,_⟩ := prep_view y
  obtain ⟨value,sz,gas,ptr,sp⟩ := finish_view (prepared y)
  refine ⟨value.trans (arg.trans ?_),sz.trans (r2.trans len),gas.trans (r1.trans len),ptr.trans r10,
    sp.trans (congrArg (· - 8) (stack.trans (c.regs RSP (by decide) (by decide))))⟩
  have := h.slot
  have := h.packet
  have := h.small
  rw [c.regs 1 (by decide) (by decide),Nat.mod_eq_of_lt (by unfold W64; omega)]
  rw [byte,c.keep _ (.inr (by unfold cell; omega))]
  exact h.arg

private theorem stores_keep {m : Nat → Nat} {sp r9 r8 a : Nat}
    (off : a < sp-8 ∨ sp+48 ≤ a) : stores m sp r9 r8 a = m a := by
  simp (disch := omega) only [stores,X86.upd,ite_eq_right]

private theorem spills {c : XSt} {m : Nat → Nat} {sp r9 r8 : Nat}
    (mem : c.m.mem = stores m sp r9 r8) (align : sp % 16 = 0) :
    c.m.mem (sp-8) = 0x11e713 ∧ c.m.mem (sp+40) = r9 % W64 ∧
    c.m.mem (sp+24) = 0x11b900/8 ∧ byte c (sp+39) = r8%256 := by
  rw [byte,mem,show cell (sp+39) = sp+32 by unfold cell; omega,show (sp+39)%8 = 7 by omega]
  simp (disch := omega) only [stores,X86.upd,ite_eq_right,ite_true,byte_write,and_self]

private theorem abi (h : Paid i q x) (r : Ready x) (c : Copied q x y q.code.length)
    (below : ∀ a, a ≤ 0x117018 → (issue y).m.mem a = x.m.mem a)
    (keep : ∀ a, 0x11b900 ≤ a → (issue y).m.mem a = y.m.mem a) :
    ServicePilotNormal.Input resident q (issue y) := by
  obtain ⟨arg,len,gas,ptr,stack⟩ := arguments h c
  have tk : BootPair.token false = 0x109000 := rfl
  refine ⟨r.source.transport ?_ (below _ (by omega)),(below _ (by omega)).trans r.peer,
    (below _ (by decide)).trans r.vector,?_,h.small,arg,len,gas,.inr ⟨0x11b6a0,
    ⟨by decide,by decide,by decide⟩,ptr⟩,?_⟩
  · intro a cell
    have := ServicePilotTableRun.cell_range cell
    exact below a (by omega)
  · have := r.lo; have := r.hi; have := r.align
    constructor <;> rw [stack] <;> omega
  · intro j hj
    rw [ptr,keep _ (by omega)]
    exact c.words _ hj

theorem handoff (h : Paid i q x) (r : Ready x) : ∃ c, Handoff q x c := by
  obtain ⟨y,path,c⟩ := copy h
  have mem := memory r c
  have lo := r.lo
  have hi := r.hi
  have align := r.align
  have small := h.small
  have keep (a : Nat) (off : a < x.r RSP - 8 ∨ x.r RSP + 48 ≤ a) :
      (issue y).m.mem a = y.m.mem a := by
    rw [mem]; exact stores_keep off
  have below (a : Nat) (le : a ≤ 0x117018) : (issue y).m.mem a = x.m.mem a :=
    (keep a (by omega)).trans (c.keep _ (by omega))
  obtain ⟨ra,r9,ptr,r8⟩ := spills mem align
  obtain ⟨_,_,_,pointer,stack⟩ := arguments h c
  refine ⟨issue y,path.trans (suffix_run y),abi h r c below (fun a ha => keep a (by omega)),
    stack,ra,r9,ptr,r8,?_,below _ (by decide),?_,?_,pointer,below⟩
  · intro a low off
    exact (keep _ (by omega)).trans (c.keep _ (by omega))
  · unfold cost copyCost; split <;> omega
  · intro a low high
    exact (keep a (.inr low)).trans (c.keep a (.inl high))

/-- A normal guest run follows the exact linked call and returns to the
next controller instruction. TSS context bytes are the caller's own. -/
theorem invoke (paid : Paid i q x) (ready : Ready x) (scratch : Sys.X86Trap.St) (gf : Nat → Nat) :
    ∃ c u z out n, Handoff q x c ∧ ServicePilotNormal.Execution resident q c scratch
      (fun a => UInt8.ofNat (byte c a)) gf u z out n ∧ out.r RSP = x.r RSP := by
  obtain ⟨c,hand⟩ := handoff paid ready
  obtain ⟨u,z,out,n,e⟩ := ServicePilotNormal.execute resident_checks hand.input scratch
    (fun a => UInt8.ofNat (byte c a)) gf
  refine ⟨c,u,z,out,n,hand,e,?_⟩
  rw [e.result.sp,hand.sp]
  have := ready.lo; omega

#print axioms invoke
end FormLang.Architecture.ServiceResidentStage
