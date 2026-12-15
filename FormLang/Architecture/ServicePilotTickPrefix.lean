import FormLang.Architecture.ServicePilotTickSwitch

/-! Cuts count live user instructions, not timer transitions. -/
namespace FormLang.Architecture.ServicePilotTickPrefix
open Backend.X64 Sys.KService
open BootByteWalk (Bytes)
open Sys.X86Trap (St)
open ServicePilotWitnessElf (pilot)
open ServicePilotLoadedRun (load)
open ServicePilotLiveDecode renaming Trace → Live
open ServicePilotInvokeSafety (SafeCall entryState)
open ServicePilotTickReplay (Segment)
open ServicePilotTickPoint (Point)
open ServicePilotTickSwitch (Tick Switch)

variable {ram : Bytes} {s : ServicePilotHistory.Setup} {q : Request} {u v v' : St}
  {prev next z out x y t w z' : XSt} {b m i pc j p : Nat} {a d : Tick}

structure One (call : SafeCall ram s prev q next b u z out m) (a : Tick)
    (i pc : Nat) (y x : XSt) (v : St) : Prop where
  ref : Segment (entryState s prev q u) pc y i
  switched : Switch ram s a u pc y 2 x v
  point : Point call v 2 pc y x i

theorem one (call : SafeCall ram s prev q next b u z out m) (idle : prev.m.mem 0x113000 = 0)
    (a : Tick) (i : Nat) (le : i ≤ m) : ∃ pc y x v, One call a i pc y x v := by
  obtain ⟨pc, y, ref, _⟩ := ServicePilotTickCuts.split call.decoded.run.invoke i le
  obtain ⟨x, v, sw, point⟩ := ServicePilotTickSwitch.first call idle ref a
  exact ⟨pc, y, x, v, ref, sw, point⟩

variable {call : SafeCall ram s prev q next b u z out m}

/-- Varying the second cut preserves the entire first return. -/
structure Two (first : One call a i pc y x v) (d : Tick) (j p : Nat)
    (t w z' : XSt) (v' : St) : Prop where
  path : Live pc x p w j
  ref : Live pc y p t j
  switched : Switch ram s d v p w 1 z' v'
  point : Point call v' 1 p t z' (i+j)

theorem One.two (first : One call a i pc y x v) (d : Tick) (j : Nat) (le : i+j ≤ m) :
    ∃ p t w z' v', Two first d j p t w z' v' := by
  obtain ⟨p, t, w, path, ref, atCut⟩ := first.point.cut j le
  obtain ⟨z', v', sw, point⟩ := ServicePilotTickSwitch.second atCut d
  exact ⟨p, t, w, z', v', path, ref, sw, point⟩

variable {first : One call a i pc y x v}

theorem Two.expire (both : Two first d j p t w z' v') (irr : Nat → Bool)
    (raised : irr 0 = true) (k : Nat) (le : i+j+k ≤ m) :
    ∃ r y' x' o, Live p z' r x' k ∧ Live p t r y' k ∧ Point call v' 1 r y' x' (i+j+k) ∧
      ServicePilotTickExpire.Refused (load pilot ram) v' x' r s.gf irr o := by
  obtain ⟨r, y', x', path, ref, point⟩ := both.point.cut k le
  obtain ⟨o, refused⟩ := point.expire irr raised
  exact ⟨r, y', x', o, path, ref, point, refused⟩

#print axioms one
#print axioms One.two
#print axioms Two.expire
end FormLang.Architecture.ServicePilotTickPrefix
