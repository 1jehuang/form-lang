import FormLang.Architecture.ServiceResidentWeaveFinal

namespace FormLang.Architecture.ServiceResidentWitnessElf.Weave
open Backend.X64
open Sys.KService (Request)
open Sys.X86Trap (St)
open BootByteWalk (Bytes)
open ServicePilotLiveDecode (bytes)
open ServicePilotLoadedText (decodeAt)
open ServicePilotInvokeSafety (SafeCall entryState)
open ServicePilotTickRound (Pattern)
open ServicePilotTickSwitch (Tick Switch)
open ServicePilotTickSync (Sync)
open ServicePilotTickCold (Fresh)
open ServicePilotTickPoint (Point Inactive)
open ServicePilotWitnessElf (pilot)
open ServicePilotLoadedRun (load)
open ServicePilotPrefixTimer (view entry)
open ServiceResidentDma (reserved)
open Preemption (Device)
open Fence (Outside Alike Probes)
open Interrupt (Mark Line Change Track Cut Visit Observed Sound Located)
open Burst (put)
variable {ram mem : Bytes} {s : ServicePilotHistory.Setup} {q : Request} {u v : St}
  {c next z o out x y w : XSt} {dev : Device} {b n k pc i j left : Nat}
  {tick : Tick} {a h e : Mark} {cl : SafeCall ram s c q next b u z o n}

open Burst
open BootCacheWalk (Ready)
open ServicePilotInvokeSafety (Private)
open ServicePilotGuestDecode (leave decodeInt)
open ServicePilotLoadedText (ingress window)

theorem Live.ret (l : Live cl a) (eq : a.index = n) :
    a.pc = 0x2001a1 ∧ decodeAt (bytes a.cpu) 0x2001a1 = some (.ret,1) ∧
    Guest.RetAccess.destination a.cpu = some 0x200005 ∧
    decodeInt (ingress (bytes (leave a.cpu))) (Guest.RetAccess.destination a.cpu) =
      some (129,0x200007) ∧ (∀ i, i < 16 → a.cpu.r i = z.r i) ∧
    ServiceResidentCalls.Fetch resident ram (leave a.cpu) := by
  obtain ⟨h, m, sound, rfl⟩ := l.witness
  have loc := sound.1
  obtain ⟨pcEq, ret, target, int, regs⟩ := Weave.pending loc eq
  have ready : Ready pilot .a h.cpu.m := loc.timer.ready
  have pr : Private h.cpu false (h.cpu.r RSP) 8 :=
    loc.access.2 (op := .ret) (len := 1) (by rw [pcEq]; exact ret) rfl
  have dest : Guest.RetAccess.destination (put m h.cpu) = Guest.RetAccess.destination h.cpu := by
    unfold Guest.RetAccess.destination
    rw [show (put m h.cpu).r RSP = h.cpu.r RSP from rfl, show (put m h.cpu).m = machine m h.cpu.m from rfl, translate m ready]
    cases eq : X86.xlate h.cpu.m (h.cpu.r RSP) false with
    | mk addr rest =>
      cases addr with
      | none => rfl
      | some p => simp only [mapped, inside m _ (confined pr p (by rw [eq]))]
  have text : ingress (bytes (put m (leave h.cpu))) = ingress (bytes (leave h.cpu)) := by
    unfold ingress window
    apply congrArg List.ofFn
    funext j
    apply internal
    unfold reserved
    omega
  have fetch : ServiceResidentCalls.Fetch resident ram (leave h.cpu) := by
    apply ServiceResidentCalls.fetch resident_image
    · exact loc.text
    obtain ⟨_, last, run, result⟩ := loc.remaining
    rw [show h.index = n from eq, Nat.sub_self] at run
    change some (h.pc, h.cpu) = some (0x2001a1, last) at run
    have cpuEq := (Prod.mk.inj (Option.some.inj run)).2
    subst last
    rcases result with quiet | sync
    · rw [quiet]
      exact ServicePilotTextFetch.interrupt cl.execution.start.entry cl.execution.run
    exact ServicePilotTickPages.text (ServicePilotGprRestore.ready_withReg ready _) sync.valid
  refine ⟨pcEq, ?_, ?_, ?_, regs, live_text m (x := leave h.cpu) (ServicePilotGprRestore.ready_withReg ready _) fetch⟩ <;> simp only [paint]
  · rw [decode m h.cpu (by decide)]
    exact ret
  · rw [dest]
    exact target
  rw [dest]
  change decodeInt (ingress (bytes (put m (leave h.cpu)))) _ = _
  rw [text]
  exact int

#print axioms Live.ret
end FormLang.Architecture.ServiceResidentWitnessElf.Weave
