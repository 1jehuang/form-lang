import FormLang.Architecture.ServicePlatformTemplateRun
import FormLang.Architecture.ServicePlatformReplayTerminal

/-! Evaluation strategy for the file-backed witness. The file check, mode, plan and every failure are preserved. -/
namespace FormLang.Architecture.ServicePlatformReplay
open Backend.X64ShippedImage Hardware
open BootSerialReturn (S)
open ServicePlatformBootRun (World Valid controls result)
open ServicePlatformTemplateRun (patch)
open ServicePlatformPaidSerial (plan)

def raw (w : World) (f n g l i : Nat) : Option (S × List ServiceDma.Reply) :=
  if ServicePlatformBootImage.accepts w.file then
    let d := w.start
    (ServiceModeSwitch.run (ServiceLoader.block d.1 w.mode.ip 57) w.mode).bind fun c =>
      if controls c then
        (ServicePlatformReplayTerminal.terminal d.1 w.scratch w.gf w.lsr w.s w.last w.t f n g l i c.ip).map
          (result d.2)
      else none
  else none

theorem raw_eq (w : World) (f n g l i : Nat) :
    raw w f n g l i = ServicePlatformBootRun.raw w f n g l i := by
  by_cases v : Valid w
  · obtain ⟨c,e⟩ := ServicePlatform.enter v.handoff v.2
    simp only [raw, ServicePlatformBootRun.raw, e.run, Option.bind_some, e.controls.ip,
      ServicePlatformReplayTerminal.exact v.handoff]
  rw [ServicePlatformBootRun.reject v]
  unfold raw
  split
  · rename_i yes
    have no : ¬ ServiceModeSwitch.admitted w.mode = true :=
      fun r => v ⟨ServicePlatformBootImage.accepted.mp yes,r⟩
    simp only [ServiceModeSwitch.run,ite_eq_right no,Option.bind_none]
  · rfl

def run (w : World) (limit : Nat) : Option (S × List ServiceDma.Reply) :=
  if w.file == shipped then
    (plan (patch w).lsr limit).bind fun (_,n,l,i) => raw (patch w) 60 n 62 l i
  else none

/-- The same output state and ordered replies, or the same refusal, for every input. -/
theorem exact (w : World) (limit : Nat) : run w limit = ServicePlatformTemplateRun.run w limit := by
  have same : raw = ServicePlatformBootRun.raw :=
    by funext v f n g l i; exact raw_eq v f n g l i
  unfold run ServicePlatformTemplateRun.run ServicePlatformBootRun.run
  rw [same]

#print axioms raw_eq
#print axioms exact
end FormLang.Architecture.ServicePlatformReplay
