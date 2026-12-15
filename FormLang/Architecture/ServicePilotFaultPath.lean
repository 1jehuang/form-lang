import FormLang.Architecture.ServicePilotTickRound
import FormLang.Architecture.ServicePilotTickCuts

/-! Observe both endpoints and every interior cut of the actual guest segments.
The observation need not model a fault or assume that another IRQ can return. -/
namespace FormLang.Architecture.ServicePilotFaultPath
open Backend.X64 Sys.KService
open BootByteWalk (Bytes)
open Sys.X86Trap (St)
open ServicePilotLiveDecode renaming Trace → Live
open ServicePilotInvokeSafety (SafeCall entryState)
open ServicePilotTickReplay (Segment)
open ServicePilotTickPoint (Point)
open ServicePilotTickPrefix (One Two)
open ServicePilotTickComplete (Completion)
open ServicePilotTickRaw (result)
open ServicePilotTickRound (Path Pattern)

/-- The observation index counts guest instructions since entry, not since restore. -/
def Every (P : St → Nat → Nat → XSt → Nat → Prop) (v : St) (credit pc : Nat)
    (x : XSt) (k p : Nat) (w : XSt) (n : Nat) : Prop :=
  ∀ i ≤ n, ∃ atPC y, Live pc x atPC y i ∧ Live atPC y p w (n-i) ∧ P v credit atPC y (k+i)

variable {ram : Bytes} {s : ServicePilotHistory.Setup} {q : Request} {u : St}
  {prev next z out last : XSt} {b m : Nat}
  {call : SafeCall ram s prev q next b u z out m} {plan : Pattern m}
  {P : St → Nat → Nat → XSt → Nat → Prop}

/-- Keep the switch and completion witnesses together with their segment cuts. -/
def Covers (c : SafeCall ram s prev q next b u z out m) (r : Pattern m) (last : XSt)
    (P : St → Nat → Nat → XSt → Nat → Prop) : Prop :=
  let start := ServicePilotCallWarm.post (entryState s prev q u)
  match r with
  | .quiet => last = next ∧ Every P u 3 0x200030 start 0 0x2001a1 z m
  | .once a i _ => ∃ pc y x v, One c a i pc y x v ∧
      ∃ w o, Completion c v 2 pc x i w o ∧ last = result s prev q o ∧
        Every P u 3 0x200030 start 0 pc y i ∧ Every P v 2 pc x i 0x2001a1 w (m-i)
  | .twice a d i j _ => ∃ pc y x v, ∃ first : One c a i pc y x v,
      ∃ p t w x' v', Two first d j p t w x' v' ∧
      ∃ w' o, Completion c v' 1 p x' (i+j) w' o ∧ last = result s prev q o ∧
        Every P u 3 0x200030 start 0 pc y i ∧ Every P v 2 pc x i p w j ∧
        Every P v' 1 p x' (i+j) 0x2001a1 w' (m-(i+j))

theorem cover (h : Path call plan last)
    (initial : ∀ {pc y k}, Segment (entryState s prev q u) pc y k → P u 3 pc y k)
    (resumed : ∀ {v credit pc y x k}, Point call v credit pc y x k → P v credit pc x k) :
    Covers call plan last P := by
  have before : ∀ {p w n}, Segment (entryState s prev q u) p w n →
      Every P u 3 0x200030 (ServicePilotCallWarm.post (entryState s prev q u)) 0 p w n := by
    intro p w n tr i le
    obtain ⟨pc, y, pre, rest⟩ := ServicePilotTickCuts.split tr i le
    exact ⟨pc, y, pre, rest, by rw [Nat.zero_add]; exact initial pre⟩
  have after : ∀ {v credit pc y x k p w n}, Point call v credit pc y x k →
      Live pc x p w n → Every P v credit pc x k p w n := by
    intro v credit pc y x k p w n point tr i le
    obtain ⟨atPC, state, pre, rest⟩ := ServicePilotTickCuts.split tr i le
    obtain ⟨_, _, atCut, _⟩ := point.advance pre
    exact ⟨atPC, state, pre, rest, resumed atCut⟩
  cases plan with
  | quiet => exact ⟨h, before call.decoded.run.invoke⟩
  | once =>
    obtain ⟨pc, y, x, v, f, w, o, done, eq⟩ := h
    exact ⟨pc, y, x, v, f, w, o, done, eq, before f.ref, after f.point done.path⟩
  | twice =>
    obtain ⟨pc, y, x, v, f, p, t, w, x', v', g, w', o, done, eq⟩ := h
    exact ⟨pc, y, x, v, f, p, t, w, x', v', g, w', o, done, eq,
      before f.ref, after f.point g.path, after g.point done.path⟩

#print axioms cover
end FormLang.Architecture.ServicePilotFaultPath
