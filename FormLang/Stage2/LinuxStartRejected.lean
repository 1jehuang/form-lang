import FormLang.Stage2.LinuxStartResult
import FormLang.Stage2.HostedDriverEarly

/-!
# Physical rejection before the proof jobs exist

The machine is launched without any premise that a closure could be
loaded or the source planned. Reuse the actual lowered driver and the
same compiler and stderr implementations. Failure needs neither a
successful proof audit nor a functioning publication service.
-/
namespace FormLang.Stage2.LinuxStart
open Artifact (Bytes)
open LinuxExec (State returnIP)
open HostPort (Window Stack Deep view Event)
open HostPort.Nested (Isolated)
open HostedDriver (Build Origin Transfer St Conclusion HandOff Blame Motion service implementation depth)

variable {j : Build} {w : Window} {prog : Bytes} {x y z a b final : State}
  {t : St} {k : Transfer} {pc : Nat} {logs : List Event} {d : Deep w 256}

open HostedDriver (Launch EarlyExit requestState discard Thread)
open HostedCompile (Early admission)
open ProofInbox (observations load ReadRounds)
open HostPort (Action)
open HostPort.Log (text)

variable {s : St} {u : HostedCompile.St} {es fs : List Event} {ev : Event}

structure Rejected (j : Build) (w : Window) (prog : Bytes) (x final : State) (k : Transfer)
    (logs : List Event) : Prop where
  chain : ∃ y z t pc a b, ∃ d : Deep w 256, Loaded j w prog x y z ∧
    EarlyExit j (initial w z) k t logs ∧
    Driver.Run j.seed d z final (service k) (implementation j k d.host) (k.issued ++ logs) pc a b t

theorem Machine.prepare (h : Machine j w prog x) :
    ∃ y z s, Loaded j w prog x y z ∧ Launch j (initial w z) s := by
  obtain ⟨_,_,loaded⟩ := h.load
  obtain ⟨_,path,ready,index⟩ := HostedDriver.Entry.prepare_indexed (loaded.input h.paths)
  exact ⟨_,_,_,loaded,path,ready,index⟩

theorem Loaded.reject (l : Loaded j w prog x y z) (h : Machine j w prog x)
    (start : Launch j (initial w z) s) (early : Early j.seed j.input j.world (requestState s) u es) :
    ∃ final logs, Rejected j w prog x final (discard s u es) logs := by
  have d : Deep w 256 := h.deep.shorten (by decide)
  obtain ⟨pc,a,launch⟩ := l.launch h d
  obtain ⟨t,logs,c⟩ := start.exit_early early
  have provide := c.returning.provide h.verified launch.stack (d.host_deep h.deep) (h.isolated.host d) c.allowed
  obtain ⟨b,m⟩ := launch.dispatch c.path c.contract provide
  obtain ⟨final,run⟩ := launch.complete h.isolated m.inside m.returned
  exact ⟨final,logs,y,z,t,pc,a,b,d,l,c,run⟩

namespace Rejected
variable (h : Rejected j w prog x final k logs)
include h

theorem exit : LinuxExec.fetch j.seed 0x177 = some .syscall ∧ final.reg .rax = 60 ∧
    (final.reg .rdi).toNat = 1 ∧ (final.reg .rsp).toNat = w.sp ∧ (view w final).mem 64 = 1 := by
  obtain ⟨_,_,_,_,_,_,_,_,c,run⟩ := h.chain
  exact ⟨run.exit.1,run.exit.2.1,run.exit.2.2.trans (by rw [c.status]),run.sp,
    (run.mapped 64 (by decide)).trans c.status⟩

theorem no_publish : k.result 75 ≠ 0 ∧ k.packets = [] ∧
    (k.issued ++ logs).map Event.command = [23,3,3] ∧
    (∀ ev ∈ k.calls, ev.command ≠ 21 ∧ ev.command ≠ 37 ∧ (ev.command = 20 → ev.before 50000 ≤ 2)) ∧
    ∀ seed tr file, ProofGate.receiptAny seed (observations j.input.env) j.input.path tr file = false := by
  obtain ⟨_,_,_,_,_,_,_,_,c,_⟩ := h.chain
  exact ⟨c.failed,c.empty,c.commands,c.rejected.commands,HostedCompile.no_receipt c.rejected.denied⟩

theorem diagnostic : logs.map text =
    [ProofDriver.read k.final.mem (k.final.mem (1000 + k.result 75)) (k.final.mem (2000 + k.result 75)),[10]] := by
  obtain ⟨_,_,_,_,_,_,_,_,c,_⟩ := h.chain
  have newline := (c.launch.punctuation c.frame).1
  rw [c.printReady.text,← c.diagnostic.packets,c.pairs]
  simp only [List.map_cons,List.map_nil]
  congr 2
  exact ProofDriver.read_eq (SelfHost.Stage1.At_cons.mpr ⟨newline,SelfHost.Stage1.At_nil _ _⟩)

theorem stderr (split : logs = es ++ ev :: fs) :
    ∃ d : Deep w 256, ∃ pc a b ip caller u v post,
      Thread j k d.host [] pc a (ip+31) caller (k.issued ++ es) ∧
      Action j.seed d.host (service k) (k.issued ++ es) ev ip caller u 0x2a8 v post ∧
      HostPort.Stderr.Service j.seed d.host ev ip u (text ev) v ∧
      Thread j k d.host ((k.issued ++ es) ++ [ev]) (ip+40) post returnIP b fs := by
  obtain ⟨_,_,_,_,_,_,d,_,c,run⟩ := h.chain
  have path := run.interior
  rw [split,← List.append_assoc] at path
  obtain ⟨_,_,_,_,_,_,before,act,body,after⟩ := path.at_event
  have cmd := c.printReady.command ev (split.symm ▸ List.mem_append_right _ (.head _))
  obtain ⟨rfl,called⟩ := HostedDriver.Body.stderr_only body cmd
  exact ⟨d,_,_,_,_,_,_,_,_,before,act,called,after⟩

end Rejected

end FormLang.Stage2.LinuxStart
