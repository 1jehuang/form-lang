import FormLang.Architecture.ServiceResidentRejoinAgenda

namespace FormLang.Architecture.ServiceResidentWitnessElf.Rejoin
open Backend.X64
open Sys.KService (Bank Request)
open Sys.KResident (Entry)
open Sys.X86Trap (St)
open BootByteWalk (Bytes)
open ServicePilotLiveDecode (bytes)
open ServiceResidentDma (reserved)
open ServicePilotRestoreRaw (raw)
open Preemption (Device)
open Fence (Outside Probes)
open Interrupt (Mark Visit)
open Burst (put)
open ServiceResidentWipe
open Circulate (End Row)
open Sys.KResident (History)
variable {ram : Bytes} {origin : XSt} {hdr : Sys.KResident.Header} {f : Controller.Inputs}
  {st d : ServicePilotWirePoll.Status} {i n k : Nat} {bank : Bank} {tail : List Entry}
  {row : Circulate.Row} {rows : List Circulate.Row} {dst : Circulate.End}
variable {pulses : List ServiceResidentBus.Pulse} {answers : List Hardware.ServiceDma.Reply}

def Failure (ram : Bytes) (pulses : List ServiceResidentBus.Pulse)
    (answers : List Hardware.ServiceDma.Reply) (b : Enroll.S) :=
  Roundtrip.Erased false b (Done.last b false) ∧
  Probes ram pulses answers (Scrub.ram (bytes (Enroll.machine b)) (Done.last b false).stores)

/-- The continuation is ready to send NEXT with the post-debit bank or
has actually wiped RAM, including when the serial is exhausted. -/
def Finished (ram : Bytes) (origin : XSt) (hdr : Sys.KResident.Header)
    (pulses : List ServiceResidentBus.Pulse) (answers : List Hardware.ServiceDma.Reply)
    (n : Nat) (bank : Bank) (rows : List Row) : End → Prop
  | .next idx cpu io => Probes ram pulses answers (bytes cpu) ∧
      ∃ t, History n bank (rows.map Row.entry) (n+rows.length) t ∧
        Roundtrip.Ready ram origin hdr ⟨idx,n+rows.length,t,cpu,io⟩
  | .full _ _ b => Failure ram pulses answers b
  | .refused last => ∃ b, last = .post (.scrub b (Done.last b false)) ∧ Failure ram pulses answers b

theorem finish {x io first}
    (run : Circulate.Chain ram origin hdr f st d n bank tail first x io rows dst)
    (seen : Probes ram pulses answers (bytes x)) :
    Finished ram origin hdr pulses answers n bank rows dst := by
  have same := (Fence.chain run).1
  cases dst with
  | next idx cpu io =>
    obtain ⟨t,history,live⟩ := run.debits
    obtain ⟨boundary,lt,table⟩ := live idx cpu io rfl
    exact ⟨seen.also (Fence.Outside.byte same),t,history,boundary,table,lt,(run.ready rfl).1⟩
  | full first c b =>
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,recovery⟩ := run.ending
    exact ⟨Roundtrip.erased (recovery.cleanup (fun _ => none)),
      (seen.also (Fence.Outside.byte same)).also (Fence.wiped _)⟩
  | refused last =>
    obtain ⟨b,z,rfl,erased⟩ := run.ending.2
    have eq := Fence.chain_last run
    subst z
    exact ⟨b,rfl,erased,(seen.also (Fence.Outside.byte same)).also (Fence.wiped _)⟩

#print axioms finish

end FormLang.Architecture.ServiceResidentWitnessElf.Rejoin
