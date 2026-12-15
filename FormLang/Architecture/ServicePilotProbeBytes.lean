import FormLang.Architecture.ServicePilotProbeStart
import FormLang.Architecture.ServicePilotProbeMarkers
import FormLang.Architecture.ServicePilotOneLoad

/-! Prefix-local translation queries, not interleaved fetch effects or trap delivery. -/
namespace FormLang.Architecture.ServicePilotProbeBytes
open Backend.X64
open BootByteWalk (Bytes)
open ServicePilotWitnessElf (pilot pilotView)
open ServicePilotLiveDecode (Text)
open ServicePilotLoadedRun (load)
open ServicePilotOneLoad (Fetch read)
open ServicePilotProbeMarkers (data mark Result)
open ServicePilotNormal (guest)
open ServicePilotTickPages (Valid)
open ServicePilotDeliveredAD (OffTables)

private theorem off {a : Nat} (lo : 0x200000 ≤ a) : OffTables a := by
  intro t
  unfold ServicePilotDenied.TableByte
  cases t <;> simp only [Sys.KBootPages.root] <;> omega

private theorem midText {m g y} (t : Text m g) (r : Result g y)
    (ready : BootCacheWalk.Ready pilot .a g.m) : Text m (data g) := by
  let z := (g.set 0 0x201000).set 1 1
  have hz : BootCacheWalk.Ready pilot .a z.m := ServicePilotGprRestore.ready_withReg ready _
  have mem := (ServicePilotTickMemory.write (ra := 0) (rs := 1) (p := 0x107000) hz
    r.dataTarget (by change 0x201000 < X86.KBASE; decide)).2.2.2.2
  intro a lo hi
  exact (mem a (off lo)).trans ((ite_eq_right (by omega : a ≠ 0x107000)).trans (t a lo hi))

def start (v : Nat) := if v = 6 then 0x200009 else 0x200019

def window (x : XSt) (pc n : Nat) := (List.range n).map fun i => read x (pc+i)

def movBytes : List UInt8 := [0x48,0xc7,0x04,0x25,0,0x10,0x20,0,1,0,0,0]
def stopBytes (v : Nat) : List UInt8 := if v = 6 then [0x0f,0x0b] else [0xeb,0xfe]

private def file (pc n : Nat) := (List.range n).map fun i =>
  pilotView.tree.get? (ServicePilotLoadedText.fileOff (pc+i))

private theorem exactBytes {v : Nat} (kind : v = 6 ∨ v = 32) :
    file (start v) 12 = movBytes.map some ∧
    file (start v + 12) 2 = [some 0x6a, some 1] ∧
    file (start v + 14) 2 = (stopBytes v).map some := by
  rcases kind with rfl | rfl <;> decide +kernel

private theorem link {m x pc n} (f : Fetch m x) (lo : 0x200000 ≤ pc)
    (hi : pc + n ≤ 0x2001a2) : window x pc n = file pc n := by
  apply List.map_congr_left
  intro i hi'
  have := List.mem_range.mp hi'
  exact (f (pc+i) (by omega) (by omega)).2.2.2.symm.trans (pilotView.get _)

/-- Little-endian fields of the fixed MOV and PUSH encodings. The exact
windows below also establish that none of the byte queries failed. -/
def field (w : List (Option UInt8)) (offset size : Nat) : Nat :=
  ((w.drop offset).take size).foldr (fun b n => (b.getD 0).toNat + 256*n) 0

structure Path (ram : Bytes) (v : Nat) (g y : XSt) : Prop where
  result : Result g y
  text : Text (load pilot ram) y
  fetch : Fetch (load pilot ram) y
  initial : Fetch (load pilot ram) g
  mid : Fetch (load pilot ram) (data g)
  mov : window g (start v) 12 = movBytes.map some
  push : window (data g) (start v + 12) 2 = [some 0x6a, some 1]
  terminal : window y (start v + 14) 2 = (stopBytes v).map some
  pc : start v + 14 = if v = 6 then 0x200017 else 0x200027
  executed : y = mark g
  destination : (X86.xlate g.m (field (window g (start v) 12) 4 4) true).1 = some 0x107000
  stored : y.m.mem 0x107000 = field (window g (start v) 12) 8 4
  pushed : y.m.mem 0x108ff8 = field (window (data g) (start v + 12) 2) 1 1
  self : v = 32 → start v + 14 + 2 + field (window y (start v + 14) 2) 1 1 = start v + 14 + 256

theorem run {ram x v scratch u} (t : Text (load pilot ram) x)
    (h : ServicePilotProbeStart.Started x v scratch u) (kind : v = 6 ∨ v = 32) :
    Path ram v (guest pilot x u) (mark (guest pilot x u)) := by
  let g := guest pilot x u
  have p := h.prepared
  have valid : Valid g.m.tlb := p.ht.symm ▸ ServicePilotTickPages.cold
  have r := ServicePilotProbeMarkers.run (x := g) p.ready valid p.hk p.sp
  have first : Text (load pilot ram) g := by
    intro a lo hi
    exact (p.controller a (by omega)).trans ((h.saved.controller a (by omega)).trans (t a lo hi))
  have last : Text (load pilot ram) (mark g) := by
    intro a lo hi
    exact (r.frame a (off lo) (by omega) (by omega)).trans (first a lo hi)
  have f := ServicePilotOneLoad.fetch first (ServicePilotTickPages.text p.ready valid)
  have m := ServicePilotOneLoad.fetch (midText first r p.ready)
    (ServicePilotTickPages.text r.midReady r.midValid)
  have l := ServicePilotOneLoad.fetch last (ServicePilotTickPages.text r.ready r.valid)
  have bounds : 0x200009 ≤ start v ∧ start v ≤ 0x200019 := by unfold start; split <;> decide
  obtain ⟨a,b,c⟩ := exactBytes kind
  have mov := (link (pc := start v) (n := 12) f (by omega) (by omega)).trans a
  have push := (link (pc := start v + 12) (n := 2) m (by omega) (by omega)).trans b
  have stop := (link (pc := start v + 14) (n := 2) l (by omega) (by omega)).trans c
  refine ⟨r,last,l,f,m,mov,push,stop,?_,rfl,?_,?_,?_,?_⟩
  · rcases kind with rfl | rfl <;> decide
  · rw [mov]; exact r.dataTarget
  · rw [mov]; exact r.data
  · rw [push]; exact r.stack
  · intro eq
    rw [stop,eq]
    decide

/-- The very RIP selected by restore indexes all three translated windows. -/
theorem restored {ram x v scratch u} (h : ServicePilotProbeStart.Started x v scratch u)
    {y} (p : Path ram v (guest pilot x u) y) :
    window (guest pilot x u) u.rip 12 = movBytes.map some ∧
    window (data (guest pilot x u)) (u.rip + 12) 2 = [some 0x6a, some 1] ∧
    window y (u.rip + 14) 2 = (stopBytes v).map some ∧
    u.rip + 14 = (if v = 6 then 0x200017 else 0x200027) := by
  rw [h.ip]
  exact ⟨p.mov, p.push, p.terminal, p.pc⟩

#print axioms run
#print axioms restored
end FormLang.Architecture.ServicePilotProbeBytes
