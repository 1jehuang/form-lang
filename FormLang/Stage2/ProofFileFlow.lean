import FormLang.Stage2.ProofFilePread
import FormLang.Stage2.HostedFileJournalCloseScript

/-!
# Observe one slot-20 run at every actual syscall in order

The extra indices retain the input to SYSCALL, the kernel reply and the
state after the result store. A transfer contributes no syscall. A single
list witnesses all cuts, even if two logical events have the same words.
This is an instrumentation of Realized, not a new file-service semantics.
-/
namespace FormLang.Stage2.HostedFile.Journal
open Artifact (Bytes)
open HostPort (Event)
open HostPath (Parts key)
open HostFile (Directory)
open Install (Device)
open HostPort (Window view)
open LinuxExec (State returnIP)
open LinuxSeed (hostWords address imageBase)
open ProofGate.FileSlot (service impl Native Body)
variable {seed bs : Bytes} {w : Window} {x y z : State} {pc dst site exit n : Nat}
  {a : Parts} {d : Directory} {f : Device} {m : Mem} {rd : ReadReplies} {wr : WriteReplies}
  {t : St} {es hist pre tail : List Event} {e : Event}

structure Exchange where
  input : State
  reply : State
  stored : State

abbrev Exchange.args (s : Exchange) := HostPort.Raw.args s.input
abbrev Exchange.rc (s : Exchange) := (s.reply.reg .rax).toNat

structure Row where
  event : Event
  syscall : Option Exchange

/-- Only raw machine registers, including RAX *before* the result store. -/
def Exchange.change (s : Exchange) : Option Mutation :=
  match s.args.number with
  | 257 => if s.args.arg2 = LinuxPort.addr 53000 then some (.create s.args.arg1 s.rc) else none
  | 1 => some (.write s.args.arg1 s.args.arg3 s.rc)
  | 263 => some (.unlink s.args.arg1 s.rc)
  | 264 | 316 => some (.rename s.args.arg1 s.rc)
  | _ => none

def Exchange.step (s : Exchange) : Option CloseStep :=
  if s.args.number = 3 then some (.close s.args.arg1 s.rc) else s.change.map .change

def Row.change (row : Row) := row.syscall.bind Exchange.change
def Row.step (row : Row) := row.syscall.bind Exchange.step

inductive Sample (seed : Bytes) (w : Window) : Row → Nat → State → Nat → State → Prop where
  | raw {t : St} {r : Reply} {ip u reply v} (run : HostPort.Raw.Run seed w t r ip u reply v) :
      Sample seed w ⟨sys t r,some ⟨HostPort.Raw.atSyscall u t,reply,v⟩⟩ ip u 0x2ef v
  | copy {e : Event} {ip u} {pc : Nat} {v} (cmd : e.command = 5 ∨ e.command = 6)
      (run : HostPort.Pack.Run seed w e ip u pc v) : Sample seed w ⟨e,none⟩ ip u pc v

inductive Flow (seed : Bytes) (w : Window) :
    List Event → Nat → State → Nat → State → List Row → Prop where
  | done {hist : List Event} {pc : Nat} {x : State} {dst : Nat} {z : State} {n : Nat} (steps : LinuxExec.Steps seed w.env pc x dst z n) :
      Flow seed w hist pc x dst z []
  | cons {hist : List Event} {pc : Nat} {x : State} {dst : Nat} {z : State} {ip caller u}
      {exit : Nat} {v post} {row : Row} {rs} {n : Nat}
      (steps : LinuxExec.Steps seed w.env pc x (ip+31) caller n)
      (action : HostPort.Action seed w service hist row.event ip caller u exit v post)
      (sample : Sample seed w row ip u exit v)
      (tail : Flow seed w (hist ++ [row.event]) (ip+40) post dst z rs) :
      Flow seed w hist pc x dst z (row :: rs)

variable {row : Row} {rs before after : List Row} {s : Exchange}

theorem sample_all (path : HostPort.Realized seed w service (impl seed w) hist pc x dst y es) :
    ∃ rs, rs.map Row.event = es ∧ Flow seed w hist pc x dst y rs := by
  induction path with
  | silent run => exact ⟨[],rfl,.done run⟩
  | cons steps act body _ ih =>
    obtain ⟨_,rfl,flow⟩ := ih
    cases body with
    | transfer cmd run => exact ⟨_,rfl,.cons steps act (.copy cmd run) flow⟩
    | syscall run => exact ⟨_,rfl,.cons steps act (.raw run) flow⟩

theorem Sample.body (h : Sample seed w row site x exit y) : Body seed w row.event site x exit y := by
  cases h with
  | raw run => exact .syscall run
  | copy cmd run => exact .transfer cmd run

theorem Flow.realized (h : Flow seed w hist pc x dst y rs) :
    HostPort.Realized seed w service (impl seed w) hist pc x dst y (rs.map Row.event) := by
  induction h with
  | done run => exact .silent run
  | cons steps act sample _ ih => exact .cons steps act sample.body ih

theorem Flow.cut (h : Flow seed w hist pc x dst y (before ++ row :: after)) :
    ∃ ip caller u exit v post,
      Flow seed w hist pc x (ip+31) caller before ∧
      HostPort.Action seed w service (hist ++ before.map Row.event) row.event ip caller u exit v post ∧
      Sample seed w row ip u exit v ∧
      Flow seed w ((hist ++ before.map Row.event) ++ [row.event]) (ip+40) post dst y after := by
  induction before generalizing hist pc x with
  | nil =>
    cases h with
    | cons steps act body tail =>
      simp only [List.map_nil,List.append_nil]; exact ⟨_,_,_,_,_,_,.done steps,act,body,tail⟩
  | cons a xs ih =>
    cases h with
    | cons steps act sample tail =>
      obtain ⟨_,_,_,_,_,_,first,call,one,last⟩ := ih tail
      simp only [List.map_cons,List.append_assoc,List.singleton_append] at call last ⊢
      exact ⟨_,_,_,_,_,_,.cons steps act sample first,call,one,last⟩

/-- The entire kernel response region outside the separate result word. -/
structure Observed (w : Window) (e : Event) (s : Exchange) : Prop
    extends AtSyscall w e s.input s.reply s.stored where
  response : ∀ i < hostWords, i ≠ 9987 → (view w s.reply).mem i = e.after i

theorem Sample.observed (h : Sample seed w row site x exit y) (raw : row.syscall = some s) :
    Observed w row.event s := by
  cases h with
  | copy => contradiction
  | raw run =>
    cases Option.some.inj raw
    refine ⟨AtSyscall.of_run run,?_⟩
    intro i hi ne
    exact (run.packet.mapped run.request.ram i hi).trans (ite_eq_right ne).symm

theorem Sample.raw_iff (h : Sample seed w row site x exit y) :
    row.event.command = 4 ↔ ∃ s, row.syscall = some s := by
  cases h with
  | raw => exact ⟨fun _ => ⟨_,rfl⟩,fun _ => rfl⟩
  | copy cmd => simp; omega

theorem Observed.change_eq (o : Observed w e s) : s.change = packet e := by
  rw [Exchange.change,Exchange.args,o.args,Exchange.rc,o.reply_rax,packet,o.command]
  rfl

theorem Observed.step_eq (o : Observed w e s) : s.step = closeStep e := by
  rw [Exchange.step,o.change_eq,Exchange.args,o.args,Exchange.rc,o.reply_rax,closeStep,closePacket,o.command]
  by_cases test : e.before 9980 = 3 <;> simp [call,test]

theorem Sample.eq (h : Sample seed w row site x exit y) :
    row.change = packet row.event ∧ row.step = closeStep row.event := by
  by_cases cmd : row.event.command = 4
  · obtain ⟨_,eq⟩ := h.raw_iff.mp cmd
    have o := h.observed eq
    rw [Row.change,Row.step,eq,Option.bind_some,Option.bind_some]
    exact ⟨o.change_eq,o.step_eq⟩
  cases raw : row.syscall with
  | some s => exact (cmd (h.raw_iff.mpr ⟨_,raw⟩)).elim
  | none => simp [Row.change,Row.step,closeStep,closePacket,packet,cmd,raw]

theorem Flow.projections (h : Flow seed w hist pc x dst y rs) :
    rs.filterMap Row.change = (rs.map Row.event).filterMap packet ∧
    rs.filterMap Row.step = (rs.map Row.event).filterMap closeStep := by
  induction h with
  | done => exact ⟨rfl,rfl⟩
  | cons steps act sample _ ih =>
    simp only [List.map_cons,List.filterMap_cons,sample.eq.1,sample.eq.2,ih.1,ih.2,and_self]

end FormLang.Stage2.HostedFile.Journal
