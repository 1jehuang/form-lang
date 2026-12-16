import FormLang.Architecture.ServiceResidentFrontDefs
import FormLang.Architecture.ServiceResidentNonceChain

namespace FormLang.Architecture.ServiceResidentWitnessElf.Nonce
open Backend.X64 ServiceResidentWipe ServiceResident.Raw
open ServicePilotWirePoll (Status)
open ServicePilotLiveDecode (bytes)

/-- A prefix of the actual terminal run, on the returned register file and RAM. -/
structure Wiping (w : XSt) (ie : Bool) (v : Scrub.S) : Prop where
  map : Scrub.Mapped w 0x1003da false 20523
  part : ∃ j, Scrub.run (Scrub.ram (bytes w)) (Scrub.live (bytes w)) j
    (Scrub.start 0x1003da w.r w.zf w.df ie) = some v

/-- Local segment evidence obtained from execution, not a precondition on the tapes. -/
inductive Reached (x : XSt) (ie : Bool) (st d : Status) : State → Prop where
  | setup {n p} : Prime.run n (Prime.start x) = some p → Reached x ie st d (.prior (.setup p))
  | serial {n p u} : Prime.Setup x p → Hello.run p.mem st n (Hello.start p) = some u →
      Reached x ie st d (.prior (.serial p u))
  | scrub {p u w} : Prime.Setup x p → Wiping (Hello.returned x p u) ie w →
      Reached x ie st d (.prior (.scrub p u w))
  | intake {p s} : Prime.Setup x p → Tracked (Prime.arrive x p) d s →
      Reached x ie st d (.intake p s)
  | refusal {p s w} : Prime.Setup x p → Tracked (Prime.arrive x p) d s → s.pc = 0x1003da →
      Wiping (returned x p s) ie w → Reached x ie st d (.refusal p s w)

/-- The byte view immediately before applying any recorded scrub stores. -/
def State.source : State → BootByteWalk.Bytes
  | .prior (.setup p) | .prior (.serial p _) | .prior (.scrub p _ _) => Prime.image p.mem
  | .intake _ s | .refusal _ s _ => Prime.image s.base.m.mem

def State.erased : State → List Nat
  | .prior (.scrub _ _ w) | .refusal _ _ w => w.stores
  | _ => []

def State.memory (v : State) := Scrub.ram v.source v.erased

def State.written : State → Nat
  | .prior _ => 0
  | .intake _ s | .refusal _ s _ => committed s

def State.latch : State → Option UInt8
  | .intake _ s => if s.pc = 0x11e24f then some s.ax.toUInt8 else none
  | _ => none

variable {w : XSt} {ie : Bool} {u v : Scrub.S}

theorem Wiping.beginAt (ie : Bool) (m : Scrub.Mapped w 0x1003da false 20523) :
    Wiping w ie (Scrub.start 0x1003da w.r w.zf w.df ie) := ⟨m,0,rfl⟩

theorem Wiping.next (a : Wiping w ie u)
    (h : Scrub.step (Scrub.ram (bytes w)) (Scrub.live (bytes w)) u = some v) : Wiping w ie v := by
  obtain ⟨k,r⟩ := a.part
  refine ⟨a.map,k+1,?_⟩
  rw [Scrub.run_add,r]
  change Scrub.run _ _ 1 u = _
  rw [Scrub.run,h]
  rfl

theorem Wiping.prefix_at (a : Wiping w ie u) :
    ∃ k, k ≤ 20523 ∧ Scrub.Prefix resident (bytes w) k u := by
  obtain ⟨k,r⟩ := a.part
  obtain ⟨le,pre,_⟩ := a.map.every r
  exact ⟨k,le,pre⟩

#print axioms Wiping.next
#print axioms Wiping.prefix_at
end FormLang.Architecture.ServiceResidentWitnessElf.Nonce
