import FormLang.Stage2.LinuxStartArgs
import FormLang.Stage2.LinuxStartText
import FormLang.Stage2.LinuxStartDriverReturn
import FormLang.Stage2.HostedDriverMotion

/-!
# The actual Linux invocation of the ordinary driver

Begin at offset 0x100 with three argument pointers and ordinary zeroed
BSS. The text terminator comes from outside the REP span. The private
stack is translated and shared across the caller and each nested
service. On the returning branch the final observation is the exit
syscall input at 0x177, not a theorem about an OS or a waiting parent.
-/
namespace FormLang.Stage2.LinuxStart
open Artifact (Bytes)
open LinuxExec (State returnIP)
open HostPort (Window Stack Deep view Event)
open HostPort.Nested (Isolated)
open HostedDriver (Build Origin Transfer St Conclusion HandOff Blame Motion service implementation depth)

variable {j : Build} {w : Window} {prog : Bytes} {x y z a b final : State}
  {t : St} {k : Transfer} {pc : Nat} {logs : List Event} {d : Deep w 256}

structure Machine (j : Build) (w : Window) (prog : Bytes) (x : State) : Prop where
  verified : LinuxSeed.verify j.seed = true
  mount : HostedCompile.Resolve.Mounted j.input j.world
  stack : Stack w
  deep : Deep w (256+depth)
  isolated : Isolated w
  args : Args.Initial w x prog j.input.path j.target.raw
  paths : Args.Paths j.input j.root j.target

structure Setup (j : Build) (w : Window) (prog : Bytes) (x : State) : Prop where
  origin : Origin j
  stack : Stack w
  deep : Deep w (256+depth)
  isolated : Isolated w
  args : Args.Initial w x prog j.input.path j.target.raw
  paths : Args.Paths j.input j.root j.target

theorem Setup.machine (h : Setup j w prog x) : Machine j w prog x :=
  ⟨h.origin.verified,h.origin.mount,h.stack,h.deep,h.isolated,h.args,h.paths⟩

structure Loaded (j : Build) (w : Window) (prog : Bytes) (x y z : State) : Prop where
  argv : Args.Result j.seed w x prog j.input.path j.target.raw y
  table : Text.Result j.seed w y z

def initial (w : Window) (z : State) : St := ⟨fun _ => 0,(view w z).mem⟩

theorem Machine.load (h : Machine j w prog x) : ∃ y z, Loaded j w prog x y z := by
  obtain ⟨y,args⟩ := Args.start h.verified h.stack h.args
  obtain ⟨z,init⟩ := Text.start h.verified h.stack args.sp args.base args.limit args.r8 args.df
  exact ⟨y,z,args,init⟩

theorem Setup.load (h : Setup j w prog x) : ∃ y z, Loaded j w prog x y z := h.machine.load

private theorem terminated {m : Nat → Nat} {words : List Nat}
    (copy : SelfHost.At m 300000 words) (last : m (300000 + words.length) = 0) :
    SelfHost.At m 300000 (words ++ [0]) :=
  SelfHost.Stage1.At_append.mpr ⟨copy,SelfHost.Stage1.At_cons.mpr
    ⟨last,SelfHost.Stage1.At_nil m _⟩⟩

theorem Loaded.input (l : Loaded j w prog x y z) (paths : Args.Paths j.input j.root j.target) :
    HostedDriver.Entry.Input j.input j.root j.target (initial w z) := by
  apply l.argv.layout.entry paths
  · intro i hi ne
    exact l.table.frame i (Nat.lt_trans hi (by decide)) ne (.inl (by omega))
  · exact (HostPort.view_fits w z (by decide : 20 ≤ 26)).mem
  · rw [show HostedDriver.Table.codes = LinuxSeed.resourceWords LinuxSeed.hostText from rfl]
    exact terminated l.table.resources (l.table.sentinel l.argv.layout.sentinel)

theorem Loaded.launch (l : Loaded j w prog x y z) (h : Machine j w prog x) (d : Deep w 256) :
    ∃ pc a, Driver.Start j.seed d z pc a :=
  Driver.start h.verified h.stack d l.table.sp l.table.base l.table.limit l.table.df

theorem Loaded.enter (l : Loaded j w prog x y z) (h : Setup j w prog x) (d : Deep w 256) :
    ∃ pc a, Driver.Start j.seed d z pc a := l.launch h.machine d

/-- This common path is used even when acquisition or planning fails. -/
theorem Driver.Start.dispatch (launch : Start j.seed d z pc a)
    (path : HostedDriver.Run HostedDriver.B.entry (initial w z) HostedDriver.B.halt t (k.issued ++ logs))
    (calls : HostPort.Contract (service k) (k.issued ++ logs))
    (provide : HostPort.Provides j.seed d.host (implementation j k d.host) [] (k.issued ++ logs)) :
    ∃ b, Motion j k d.host pc a b t logs := by
  have source := HostedDriver.verified_code launch.verified
  change HostPort.SafePath HostedDriver.program.body HostedDriver.program.body
    (NamedScalar.view HostedDriver.program.names.length (⟨fun _ => 0,(view w z).mem⟩ : Isa.MSt)) [] t _ at path
  have homes := source.1.valid.homes
  obtain ⟨u,trace,out⟩ := path.lower source.1.lowered (launch.rel.fits homes) calls.replies
  obtain ⟨b,inside,ret⟩ := (launch.install source.2).return_realized launch.stack launch.entry
    launch.rel trace calls provide homes out
  exact ⟨b,inside,ret⟩

theorem Driver.Start.execute (launch : Start j.seed d z pc a) (o : Origin j)
    (deep : Deep w (256+depth)) (iso : Isolated w) (c : Conclusion j (initial w z) k t logs)
    (blame : Blame k) : ∃ b, Motion j k d.host pc a b t logs :=
  launch.dispatch c.path (c.contract blame) (c.provide blame o launch.stack (d.host_deep deep) (iso.host d))

/-- All intermediate registers, responses, action sites and status are
witnesses, not inputs to the process construction. -/
structure Command (j : Build) (w : Window) (prog : Bytes) (x final : State) (k : Transfer)
    (logs : List Event) : Prop where
  chain : ∃ y z t pc a b, ∃ d : Deep w 256, Loaded j w prog x y z ∧
    Conclusion j (initial w z) k t logs ∧
    Driver.Run j.seed d z final (service k) (implementation j k d.host) (k.issued ++ logs) pc a b t

theorem Loaded.complete (l : Loaded j w prog x y z) (h : Setup j w prog x)
    (hand : HandOff j (initial w z) k) (blame : Blame k) :
    ∃ final logs, Command j w prog x final k logs := by
  have d : Deep w 256 := h.deep.shorten (by decide)
  obtain ⟨pc,a,launch⟩ := l.enter h d
  obtain ⟨t,logs,c⟩ := hand.conclude h.origin
  obtain ⟨b,m⟩ := launch.execute h.origin h.deep h.isolated c blame
  obtain ⟨final,run⟩ := launch.complete h.isolated m.inside m.returned
  exact ⟨final,logs,y,z,t,pc,a,b,d,l,c,run⟩

namespace Command
variable (h : Command j w prog x final k logs)
include h

theorem exit : LinuxExec.fetch j.seed 0x177 = some .syscall ∧ final.reg .rax = 60 ∧
    (final.reg .rdi).toNat = (if k.Passed then 0 else 1) ∧ (final.reg .rsp).toNat = w.sp := by
  obtain ⟨_,_,_,_,_,_,_,_,c,run⟩ := h.chain
  refine ⟨run.exit.1,run.exit.2.1,?_,run.sp⟩
  rw [run.exit.2.2,c.status]
  split <;> decide

theorem success : (final.reg .rdi).toNat = 0 ↔ k.result 75 = 0 ∧ k.reply 50005 = 1 := by
  rw [h.exit.2.2.1]
  change _ ↔ k.Passed
  split <;> simp_all only [iff_self,Nat.one_ne_zero]

theorem status : (view w final).mem 64 = (final.reg .rdi).toNat := by
  obtain ⟨_,_,_,_,_,_,_,_,c,run⟩ := h.chain
  exact (run.mapped 64 (by decide)).trans (c.status.trans h.exit.2.2.1.symm)

end Command

end FormLang.Stage2.LinuxStart
