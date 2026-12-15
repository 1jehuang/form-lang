import FormLang.Architecture.ServicePilotInvokeData
import FormLang.Architecture.ServicePilotInvokeStack
import FormLang.Architecture.ServicePilotBootWindow

/-! One live Invoke boundary, from the end of the shim CALL through the
pending RET. For each *attempted* data or stack operand, derive the address
and translation, not an implication whose premise is a successful access.
Instruction fetch, the cold CALL and a possible first timer interrupt are
separate projections of this same normal invocation. No hardware interrupt
recognition, dispatch execution or resumption is asserted. -/
namespace FormLang.Architecture.ServicePilotInvokeSafety
open Backend.X64 Sys.KService Sys.KBootPages
open Sys.X86Trap (St)
open BootByteWalk (Bytes)
open ServicePilotWitnessElf (pilot)
open ServicePilotLoadedRun (load)
open ServicePilotLoadedText (decodeAt)
open ServicePilotLiveDecode (bytes)
open ServicePilotCallWarm renaming post → afterCall
open ServicePilotNormal (guest Execution)
open ServicePilotRecurring (input counter Cleared)
open ServicePilotHistory (Setup Schedule History expected)
open ServicePilotBootWindow (start inputsOf)
open ServicePilotPrefixTimer (entry view Delivered)

/-- Direction, virtual start and width. LEA computes an address but does
not dereference it. Include even the subword forms and ordinary stores. -/
def attempt (y : XSt) : XInstr → Option (Bool × Nat × Nat)
  | .ld _ a => some (false,y.r a,8)
  | .ldz w _ a => some (false,y.r a,w)
  | .st a _ => some (true,y.r a,8)
  | .stn w a _ => some (true,y.r a,w)
  | .push _ => some (true,y.r RSP - 8,8)
  | .pop _ | .ret => some (false,y.r RSP,8)
  | .movI .. | .lea .. | .leaS .. | .movR .. | .zero .. | .subR .. | .cmovb ..
  | .test .. | .jz .. | .jmp .. | .mfence => none

/-- Exact initialized cells, including the saved register and return address.
An unsupported operation is a contradiction, not an unchecked access. -/
def Checked (q : Request) (g y : XSt) (pc len : Nat) : XInstr → Prop
  | .ld d a => ∃ j, ServicePilotInvokeData.Read q y d a j
  | .push r => ServicePilotInvokeStack.Push g y r
  | .pop r => ServicePilotInvokeStack.Pop g y r
  | .ret => ServicePilotInvokeStack.Ret y pc len
  | .ldz .. | .st .. | .stn .. => False
  | i => attempt y i = none ∧ (exec1 i y).m.mem = y.m.mem

structure Private (y : XSt) (wr : Bool) (v width : Nat) : Prop where
  quad : width = 8
  aligned : v % 8 = 0
  translated : ∃ a, a % 8 = 0 ∧ ∀ i < 8, privateByte .a (a+i) ∧ ¬ privateByte .b (a+i) ∧
    (X86.xlate y.m (v+i) wr).1 = some (a+i)

variable {ram : Bytes} {q : Request} {g x y z out : XSt} {scratch u : St} {gf : Nat → Nat}
  {pc k len n v width : Nat} {op : XInstr} {wr : Bool}

private theorem slot (s : ServicePilotInvokeStack.Slot y wr v) : Private y wr v 8 :=
  ⟨rfl,s.aligned.1,_,s.aligned.2,fun i h =>
    let b := s.bytes i h
    ⟨b.own,b.isolated,b.live⟩⟩

theorem Checked.safe (h : Checked q g y pc len op) (a : attempt y op = some (wr,v,width)) :
    Private y wr v width := by
  cases op <;> try contradiction
  case ld =>
    cases a
    obtain ⟨j,r⟩ := h
    refine ⟨rfl,r.aligned.1,_,r.aligned.2,?_⟩
    intro i hi
    have b := r.bytes i hi
    exact ⟨b.own.1,b.own.2,congrArg Prod.fst b.live⟩
  case push => cases a; exact slot h.access
  case pop => cases a; exact slot h.access
  case ret => cases a; exact slot h.access

private def supported : XInstr → Bool
  | .st .. | .stn .. | .ldz .. => false
  | _ => true

private theorem at_site {p : Int} (hit : fetchX Invoke.program p = some op) (offset : Int) :
    supported (withRel offset op) := by
  have all : Invoke.program.all supported := by decide +kernel
  unfold fetchX at hit
  split at hit <;> try contradiction
  have h := List.all_eq_true.mp all _ (List.mem_of_getElem? hit)
  cases op <;> exact h

private theorem next_checked (e : Execution pilot q x scratch (load pilot ram) gf u z out n)
    (d : ServicePilotOneLoad.Decoded (load pilot ram) q (guest pilot x u) z n)
    (seg : ServicePilotLiveDecode.Trace 0x200030 (afterCall (guest pilot x u)) pc y k)
    (stack : ServicePilotInvokeStack.Prefix (guest pilot x u) y pc)
    (dec : decodeAt (bytes y) pc = some (op,len)) : Checked q (guest pilot x u) y pc len op := by
  obtain ⟨p,i,_,_,hit,eq⟩ := ServicePilotInvokeData.lift_prefix e.run d seg
  have ok : supported op := by
    rw [← (Prod.mk.inj (Option.some.inj (eq.symm.trans dec))).1]
    exact at_site hit _
  cases op <;> try contradiction
  case ld => exact ServicePilotInvokeData.every_load e d seg dec
  case push => exact stack.push dec
  case pop => exact stack.pop dec
  case ret => exact stack.ret dec
  case cmovb => exact ⟨rfl,by rw [exec1]; split <;> rfl⟩
  all_goals exact ⟨rfl,rfl⟩

structure Boundary (ram : Bytes) (q : Request) (g : XSt) (u : St) (gf : Nat → Nat)
    (pc : Nat) (y : XSt) (k : Nat) : Prop where
  stack : ServicePilotInvokeStack.Prefix g y pc
  timer : ServicePilotPrefixTimer.Prefix (load pilot ram) u y pc k
  work : k+3 ≤ 95*q.code.length+78
  operand : ∀ {i l}, decodeAt (bytes y) pc = some (i,l) → Checked q g y pc l i
  irq0 : ∀ irr : Nat → Bool, irr 0 = true →
    Delivered y (view (load pilot ram) u y pc) gf irr ∧
    ServicePilotHandler.handle pilot (entry y (view (load pilot ram) u y pc) gf) =
      some ⟨.dispatch,true,2⟩

theorem Boundary.access (b : Boundary ram q g u gf pc y k) (dec : decodeAt (bytes y) pc = some (op,len))
    (a : attempt y op = some (wr,v,width)) : Private y wr v width := (b.operand dec).safe a

/-- The decoded instruction exists even at the last prefix, before RET. -/
theorem boundary (e : Execution pilot q x scratch (load pilot ram) gf u z out n)
    (d : ServicePilotOneLoad.Decoded (load pilot ram) q (guest pilot x u) z n)
    (seg : ServicePilotLiveDecode.Trace 0x200030 (afterCall (guest pilot x u)) pc y k) :
    Boundary ram q (guest pilot x u) u gf pc y k := by
  have stack := ServicePilotInvokeStack.every_prefix e d seg
  have t := ServicePilotPrefixTimer.every_prefix e d seg
  exact ⟨stack,t,(d.every_prefix seg).2.2.1,next_checked e d seg stack,fun irr h =>
    ⟨t.deliver gf irr h,ServicePilotPrefixTimer.first_tick e d seg irr h⟩⟩

variable {s : Setup} {f : Schedule} {as bs : List Request} {w mid : XSt} {l : Nat}
  {es : List Sys.KServiceMailbox.Event}

abbrev entryState (s : Setup) (prev : XSt) (q : Request) (u : St) :=
  guest pilot (input prev q s.layout) u

structure SafeCall (ram : Bytes) (s : Setup) (prev : XSt) (q : Request) (next : XSt) (b : Nat)
    (u : St) (z out : XSt) (m : Nat) : Prop extends ServicePilotOneLoad.Call ram s prev q next b u z out m where
  shim : ServicePilotInvokeStack.Call (entryState s prev q u)
  every : ∀ {pc y k}, ServicePilotLiveDecode.Trace 0x200030 (afterCall (entryState s prev q u)) pc y k →
    Boundary ram q (entryState s prev q u) u s.gf pc y k

/-- The chosen call is on the same machine and between the same two
histories. Works for both complete windows and stopped event schedules. -/
def SafeAt (ram : Bytes) (x : XSt) (f : Schedule) (w y : XSt) (n : Nat)
    (as : List Request) (q : Request) (bs : List Request) : Prop :=
  let s := f as.length
  ∃ prev next a b c u z out m,
    History ram f 0 (start ram x w) as (as.map expected) prev a ∧
    SafeCall ram s prev q next b u z out m ∧
    History ram f (as.length+1) next bs (bs.map expected) y c ∧
    n = a+(b+c) ∧ counter prev = as.length ∧ Guest.Low.Wrapper.response next = expected q ∧
    (as ≠ [] → ServicePilotReentry.Resumed prev (input prev q s.layout) u) ∧
    (∀ p, 0x107000+8*q.code.length ≤ p → p < 0x109000 →
      Scrub.Low.byte (entryState s prev q u) p = 0) ∧ Cleared next

theorem at_call (h : ServicePilotBootWindow.Prefix ram x f es w mid y k l)
    (pick : inputsOf es = as ++ q :: bs) : SafeAt ram x f w y (k+l) as q bs := by
  obtain ⟨prev,next,a,b,c,u,z,out,m,left,call,right,rest⟩ := h.at_call pick
  exact ⟨prev,next,a,b,c,u,z,out,m,left,
    ⟨call,ServicePilotInvokeStack.call call.execution,boundary call.execution call.decoded⟩,right,rest⟩

#print axioms Checked.safe
#print axioms Boundary.access
#print axioms boundary
#print axioms at_call

end FormLang.Architecture.ServicePilotInvokeSafety
