import FormLang.Stage2.HostPortCall
import FormLang.Stage2.LinuxExecAccess

/-! Common endpoints of the checked reset and logger paths. The bad path
stops at the exit(125) request, not after an assumed exit. The normal
path executes the matching RET using the actual byte-level reply. -/
namespace FormLang.Stage2.HostPort.CheckedIO
open Artifact (Bytes)
open LinuxExec (State Exit125)
open LinuxSeed (verify)

structure Endpoint (bs : Bytes) (w : Window) (ev : Event) (ip : Nat) (x : State)
    (exit : Nat) (y : State) : Prop where
  landing : Landing bs ev exit
  effect : Effect w x ev y
  fetched : LinuxExec.fetch bs exit = some .ret
  pop : LinuxExec.Steps bs w.env exit y (ip+36) (HostPort.pop y) 1
  pad : LinuxExec.Steps bs w.env (ip+36) (HostPort.pop y) (ip+40) (HostPort.pop y) 4

def Bad (bs : Bytes) (w : Window) (y : State) :=
  ∃ z, LinuxExec.Steps bs w.env 0x16d y 0x177 z 2 ∧ Exit125 bs z ∧ z.mem = y.mem

variable {bs : Bytes} {w : Window} {ev : Event} {ip exit : Nat} {x y : State}

theorem bad (ok : verify bs = true) (w : Window) (y : State) : Bad bs w y := by
  obtain ⟨_,_,file⟩ := LinuxSeed.verify_iff.mp ok
  obtain ⟨z,steps,exit,mem,_⟩ := LinuxExec.exit125 file w.env y
  exact ⟨z,steps,exit,mem⟩

theorem endpoint (req : Request bs w ev ip x) (ok : verify bs = true) (stack : Stack w)
    (landing : Landing bs ev exit) (effect : Effect w x ev y) : Endpoint bs w ev ip x exit y := by
  have pad : LinuxExec.Block bs (ip+36) (List.replicate 4 .nop ++ []) := by
    rw [List.append_nil]; exact req.site.decoded.2
  have code := landing.block ok
  exact ⟨landing,effect,code.head,req.ret stack effect code,(pad.nops _ _).1⟩

theorem Endpoint.action {service history caller dst v post}
    (h : Endpoint bs w ev ip x exit y)
    (act : Action bs w service history ev ip caller x dst v post) :
    Action bs w service history ev ip caller x exit y (HostPort.pop y) :=
  ⟨act.called,act.request,act.command,act.allowed,h.landing,h.effect,h.pop,h.pad⟩

end FormLang.Stage2.HostPort.CheckedIO
