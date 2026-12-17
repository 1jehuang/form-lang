import FormLang.Architecture.ServiceResidentBurstSpan

namespace FormLang.Architecture.ServiceResidentWitnessElf.Burst
open Backend.X64
open BootByteWalk (Bytes word)
open ServicePilotLiveDecode (bytes)
open ServiceResidentDma (reserved)
open BootCacheWalk (Ready)
open Sys.KBootPages (Tenant privateByte)
open X86 (MSt)
open Fence (Outside Alike Probes)
open Interrupt (Mark Line Change Track Cut Visit Observed Sound Located)
open Sys.KService (Request)
open Sys.X86Trap (St)
open ServicePilotInvokeSafety (SafeCall entryState attempt Private)
open ServicePilotTickRound (Pattern)
open ServicePilotTickSwitch (Tick)
open Preemption (Device)
open ServicePilotLoadedText (decodeAt)
variable {ram : Bytes} {s : ServicePilotHistory.Setup} {q : Request} {u v v' : St}
  {c next z o out g x y t w x' : XSt} {dev : Device} {b n m k pc p i j budget : Nat}
  {tick d : Tick} {r : Pattern n}
variable {cl : SafeCall ram s c q next b u z o n} {a h l e : Mark} {ts ls rs : List (Nat × Tick)}

theorem unique (left : Line a h) (right : Line a l) (eq : h.index = l.index) : h = l := by
  have run := left.exec
  rw [eq, right.exec] at run
  have pair := Prod.mk.inj (Option.some.inj run)
  have restore := left.restore.trans right.restore.symm
  have credit := left.credit.trans right.credit.symm
  cases h
  cases l
  congr 1 <;> first | exact restore | exact credit | exact eq | exact pair.1.symm | exact pair.2.symm

theorem in_line (left : Line a h) (long : Line a l) (le : h.index ≤ l.index) : Line h l := by
  obtain ⟨e, pre, idx, rest⟩ := long.split h.index left.order le
  exact unique pre left idx ▸ rest

#print axioms unique
#print axioms in_line

end FormLang.Architecture.ServiceResidentWitnessElf.Burst
