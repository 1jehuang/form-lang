import FormLang.Architecture.ServiceResidentWeaveCheckpoint
import FormLang.Architecture.ServiceResidentWeaveFits
import FormLang.Architecture.ServiceResidentWeaveReason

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
variable {t : Action} {ps qs : List Action} {ds es : List Hardware.ServiceDma.Reply}
variable {pulses : List ServiceResidentBus.Pulse} {answers : List Hardware.ServiceDma.Reply}
  {nonce : Nat} {item : Sys.KResident.Entry} {rep : Resume.Report} {stop : XSt}
  {job : Visit ram dev q rep.target.cpu out n u z next o v w}

/-- All and only prefixes within the two script allowances execute. -/
theorem prefixes (job : Visit ram dev q c out n u z next o v w) (le : k ≤ ps.length) :
    (∃ h ds, Play ram dev.setup (Interrupt.start dev.setup c q u) (ps.take k) h ds) ↔
      k ≤ front n 2 ps := by
  rw [(Live.of_visit job).can_play, ← front_iff le]
  change 0 + ticks (ps.take k) ≤ n ∧ count (ps.take k) < 3 ↔ _
  unfold Fits
  omega

/-- A script alone chooses the frontier. Only the accepted part is billed
or observed. If it stops early, use the *same* incoming CPU to deliver
INT 129 at an attempted overrun or the expiration handler on IRQ0. -/
theorem Paid.resolve (call : Paid (rep := rep) pulses answers nonce item job) (script : List Action) :
    let used := script.take (front n 2 script)
    ∃ h ds, Checkpoint (rep := rep) pulses answers nonce item job used h ds ∧
      (∀ e es, Play ram dev.setup (Interrupt.start dev.setup rep.target.cpu q u) used e es →
        h = e ∧ ds = es) ∧
      ∀ t, script[front n 2 script]? = some t →
        (¬ ∃ e es, Step ram dev.setup h t e es) ∧
        ((t = .cpu ∧ h.pc = 0x2001a1 ∧ ∃ y,
            Exit (rep := rep) ram (history pulses used) (answers ++ ds) nonce item job h y) ∨
          ∃ irq stop, t = .irq irq ∧ Expiration.AtGate ram dev.setup h irq.irr stop ∧
            Expiration.Shutdown ram (history pulses used) (answers ++ ds) nonce item rep stop) := by
  dsimp only
  obtain ⟨h,ds,path⟩ := (prefixes job (front_le n 2 script)).2 (Nat.le_refl _)
  have cert := call.checkpoint path
  refine ⟨h,ds,cert,fun _ _ r => path.unique r,?_⟩
  intro t hit
  rcases reason hit with ⟨rfl,full⟩ | ⟨irq,rfl,two⟩
  · have eq := cert.index.trans full
    obtain ⟨y,done,_⟩ := call.complete path eq
    refine ⟨?_,.inl ⟨rfl,(cert.live.ret eq).1,y,done⟩⟩
    rintro ⟨e,es,step⟩
    have le := (step.live cert.live).bound
    have idx : e.index = h.index + 1 := step.cost.1
    omega
  · obtain ⟨no,stop,gate,shutdown,_⟩ := call.timeout path two irq
    exact ⟨no,.inr ⟨irq,stop,rfl,gate,shutdown⟩⟩

#print axioms prefixes
#print axioms Paid.resolve

end FormLang.Architecture.ServiceResidentWitnessElf.Weave
