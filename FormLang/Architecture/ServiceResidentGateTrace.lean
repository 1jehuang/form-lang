import FormLang.Architecture.ServiceResidentGateReturn
import FormLang.Architecture.ServiceResidentGateEffect
import FormLang.Architecture.ServiceResidentGatePreserve
import FormLang.Architecture.ServiceResidentGateTotal

namespace FormLang.Architecture.ServiceResidentWitnessElf.Gate
open Backend.X64
open Dispatch.Low (Hit Stable touch)
open Sys.KReady.X64 (addr view)
open Sys.Kernel (CUR)
open Sys.KResident hiding Bytes
open Sys.KReady.Progress (Call Round Rounds)
open BootByteWalk (Bytes)

/-- The post-RET CPU and the live admission CPU, with no reinitialization
between. The cut theorem covers each defined run and its exact
remaining suffix, not just the agreed state after the store. -/
structure Accepted (z w : XSt) (owner : Nat) : Prop where
  text : Text z.m.mem
  mapped : Mapped z
  valid : Scheduler.Guard z
  index : Scheduler.owner z = owner
  post : w = Scheduler.takeFlag z
  path : Trail 17 (entry z) ⟨0x11e5ad,w⟩

variable {z w : XSt} {i : Nat}

theorem Accepted.cut (p : Accepted z w i) (n : Nat) :
    (run n (entry z) ≠ none ↔ n ≤ 17) ∧
    ((∃ v, run n (entry z) = some v ∧ exit v.pc) ↔ n = 17) ∧
    ∀ v, run n (entry z) = some v → Trail n (entry z) v ∧
      Trail (17-n) v ⟨0x11e5ad,w⟩ ∧ (n < 17 → v.cpu.m.mem = z.m.mem) := by
  obtain ⟨a,b,c⟩ := p.path.first (.inr rfl) n
  exact ⟨a,b,fun v r => ⟨(c v r).1,(c v r).2,
    unchanged p.text (Guard.fits p.valid) p.mapped r⟩⟩

theorem Accepted.cleared (p : Accepted z w i) :
    i < 16 ∧ z.m.mem (0x600400+32*i) = 1 ∧ w.m.mem = X86.upd z.m.mem (0x600400+32*i) 0 ∧
    w.r 5 = i ∧ w.r 13 = z.r 13 ∧ w.cf = false ∧ w.zf = true := by
  obtain ⟨loc,lt,_⟩ := clear_at p.valid
  obtain ⟨mem,_,_,idx,_,cf,zf,regs⟩ := effect p.valid
  rw [p.post,← p.index,← loc]
  exact ⟨lt,p.valid.set,mem,idx,regs 13 (by decide) (by decide) (by decide) (by decide),cf,zf⟩

/-- Native calls and their real returns in one existing projected sweep.
The first index counts the leaf, RET, and successful guard, not the rest of
the caller, I/O or job slices. A miss uses the separate idle site. -/
inductive Serving (ram : Bytes) (f : Controller.Inputs) (nonce : Nat) (last : Call) :
    XSt → List Call → List Entry → XSt → Nat → Nat → Prop where
  | idle {x y m} : Scheduler.Miss x y m last → Serving ram f nonce last x [] [] y (23+16*last.probes) 0
  | hit {x u v t m c cs e es j s b a k l} :
      Scheduler.Pick x u m c → c.owner = e.frame.owner →
      (∃ q r, Sys.KReady.X64.Native (Scheduler.enter .probe x) r q c.cost (22+16*c.probes) ∧
        r.m.mem (r.r RSP) = 0x11e550 ∧ Accepted (exec1 .ret r) u e.frame.owner) →
      Controller.Delivery ram f nonce j s b (es.map Entry.frame) u e v k →
      Serving ram f nonce last (Controller.complete v e.frame.owner) cs es t a l →
      Serving ram f nonce last x (c::cs) (e::es) t (40+16*c.probes+a) (k+l)

#print axioms Accepted.cut
#print axioms Accepted.cleared
#print axioms Serving

end FormLang.Architecture.ServiceResidentWitnessElf.Gate
