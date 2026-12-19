import FormLang.Stage2.HostPortMemory

/-!
# From fetched Form rows to the same verified ELF

The installed module supplies every row's actual bytes, register bounds,
PC-relative branch guards and final RET. A body with no port writes runs
entirely by `LinuxExec.Steps`. On each port write, consume exactly the
next dialogue obligation, retaining its ordered history for the tail.
-/
namespace FormLang.Stage2.HostPort
open Artifact (Bytes)
open LinuxSeed
open LinuxExec (State Block place ops returnIP)
open Isa (Instr MSt)

/-- The code and its landing slots are checked against the selected stage's sources.
The default keeps existing frozen-control proofs about the core only. -/
structure Installed (bs : Bytes) (id start : Nat) (code : List Instr)
    (stage : Stage := .core) : Prop where
  verified : stage.verify bs = true
  host : 20 ≤ id
  module : ∃ b pre, decode bs = some b ∧ Embedded bs b pre ⟨id,code⟩ ∧ start = offset pre

variable {stage : Stage} {bs : Bytes} {id start n : Nat} {w : Window} {initial x : State} {s t : MSt}
  {code : List Instr} {pc dst : Int} {i : Instr} {service : Service} {history es : List Event}

theorem installed_at (ok : stage.verify bs = true) (host : 20 ≤ id) (get : extract bs id = some code) :
    ∃ start, Installed bs id start code stage := by
  obtain ⟨_,_,file⟩ := verify_iff.mp ok
  obtain ⟨pre,_,order⟩ := List.append_of_mem ((extract_exact file).mp get)
  exact ⟨_,ok,host,_,pre,file,embedded file order,rfl⟩

theorem installed (ok : verify bs = true) (host : 20 ≤ id) (get : extract bs id = some code) :
    ∃ start, Installed bs id start code := installed_at (stage := .core) ok host get

theorem Installed.address (g : Installed bs id start code stage) :
    LinuxSeed.address bs id = some (imageBase+start) := by
  obtain ⟨_,_,_,e,rfl⟩ := g.module
  exact e.address

theorem Installed.ret (g : Installed bs id start code stage) : Block bs (place start code.length) [.ret] := by
  obtain ⟨_,_,_,e,rfl⟩ := g.module
  exact LinuxExec.return_block e

theorem Installed.fetched (g : Installed bs id start code stage) (f : Isa.fetch code pc = some i) :
    supported i = true ∧ inRange pc.toNat code.length i = true ∧
    2560 ≤ place start pc ∧ place start pc < 6400000 ∧
    slice bs (place start pc) 40 = bytes (slot true (place start pc) i).words := by
  obtain ⟨_,_,file,e,rfl⟩ := g.module
  obtain ⟨_,lt,read⟩ := Isa.fetch_some f
  rw [List.getElem?_eq_getElem lt,Option.some.injEq] at read
  obtain ⟨ok,range,lo,stop,wire⟩ := e.instruction pc.toNat lt
  have port : (Module.mk id code).host = true := decide_eq_true g.host
  rw [port] at wire
  subst i
  have within := Nat.le_trans stop (Nat.le_trans e.stop.1 e.stop.2)
  rw [(sections file).file] at within
  have cap := (decode_exact.mp file).1.bounds.2.1
  exact ⟨ok,range,lo,by unfold place; omega,wire⟩

private theorem bankOnly {ip j : Nat} (rel : Rel w initial s x)
    (h : SimdGuest.Host.Reaches bs w x ip x j t n) (mem : t.mem = s.mem) :
    ∃ n, Reaches bs w initial ip x j t n := by
  obtain ⟨y,run,post⟩ := h
  exact ⟨_,y,run,rel.follow post mem⟩

theorem Installed.ordinary (g : Installed bs id start code stage) (f : Isa.fetch code pc = some i)
    (rel : Rel w initial s x) (ok : Ordinary true i s) :
    ∃ n, Reaches bs w initial (place start pc) x (place start (Isa.stepI i pc s).1)
      (Isa.stepI i pc s).2.1 n := by
  have safe := ok.2 rfl
  have nonneg := (Isa.fetch_some f).1
  obtain ⟨supportedRow,range,lo,_,wire⟩ := g.fetched f
  cases i with
  | basic b =>
    simp only [Isa.stepI,LinuxExec.place_next start nonneg]
    cases b with
    | st a b =>
      have block := store_block lo supportedRow wire
      simp only [supported,decide_eq_true_eq] at supportedRow
      exact ⟨_,storeWord block rel supportedRow.1 supportedRow.2 safe ok.1⟩
    | li a v =>
      have block := LinuxExec.block lo supportedRow wire
      simp only [supported,decide_eq_true_eq] at supportedRow
      exact bankOnly rel (SimdGuest.Host.literal block rel.localRel supportedRow.1 supportedRow.2) rfl
    | add a b c =>
      have block := LinuxExec.block lo supportedRow wire
      simp only [supported,decide_eq_true_eq] at supportedRow
      exact bankOnly rel (SimdGuest.Host.add block rel.localRel supportedRow.1
        supportedRow.2.1 supportedRow.2.2 safe) rfl
    | sub a b c =>
      have block := LinuxExec.block lo supportedRow wire
      simp only [supported,decide_eq_true_eq] at supportedRow
      exact bankOnly rel (SimdGuest.Host.sub block rel.localRel supportedRow.1
        supportedRow.2.1 supportedRow.2.2) rfl
    | ld a b =>
      have block := LinuxExec.block lo supportedRow wire
      simp only [supported,decide_eq_true_eq] at supportedRow
      exact ⟨_,loadWord block rel supportedRow.1 supportedRow.2 safe⟩
    | fence =>
      have block := LinuxExec.block lo supportedRow wire
      rw [ops] at block
      exact ⟨_,x,.step block.head rfl (block.tail.skip (by decide) _ _),rel⟩
    | ldw | stw => contradiction
  | bz a d =>
    have block := LinuxExec.block lo supportedRow wire
    simp only [supported,inRange,decide_eq_true_eq] at supportedRow range
    exact bankOnly rel (SimdGuest.Host.branch block rel.localRel supportedRow.1
      supportedRow.2 nonneg (by omega)) rfl
  | jmp d =>
    have block := LinuxExec.block lo supportedRow wire
    simp only [supported,inRange,decide_eq_true_eq] at supportedRow range
    rw [ops] at block
    obtain ⟨before,edge⟩ := block.nops w.env x
    exact ⟨_,x,before.trans (edge.one (LinuxExec.relocated supportedRow nonneg (by omega) start x)),rel⟩

private theorem next {ev : Event} (h : Fragment service history (ev :: es)) :
    service history ev ∧ Command ev ∧ (Bounded ev.before → Bounded ev.after) ∧
      Fragment service (history ++ [ev]) es := by
  obtain ⟨cmd,cmds⟩ := List.forall_mem_cons.mp h.commands
  obtain ⟨reply,replies⟩ := List.forall_mem_cons.mp h.replies
  cases h.dialogue with
  | cons allowed tail => exact ⟨allowed,cmd,reply,tail,cmds,replies⟩

theorem Installed.trace (g : Installed bs id start code stage) (stack : Stack w)
    (path : Trace true code pc s dst t es) (rel : Rel w initial s x)
    (events : Fragment service history es) :
    ∃ z, Steps bs w service history (place start pc) x (place start dst) z es ∧ Rel w initial t z := by
  induction path generalizing history x with
  | refl => exact ⟨x,.silent .refl,rel⟩
  | step get ok _ ih =>
    obtain ⟨_,y,run,post⟩ := g.ordinary get rel ok
    obtain ⟨z,tail,last⟩ := ih post events
    exact ⟨z,Steps.prepend run tail,last⟩
  | port get hit after _ ih =>
    obtain ⟨supportedRow,_,lo,hi,wire⟩ := g.fetched get
    have site : Site bs (place start _) := ⟨lo,hi,_,_,supportedRow,wire⟩
    have block := store_block lo supportedRow wire
    simp only [supported,decide_eq_true_eq] at supportedRow
    obtain ⟨caller,before,sent⟩ := send block rel supportedRow.1 supportedRow.2 hit after
    obtain ⟨allowed,cmd,reply,rest⟩ := next events
    obtain ⟨u,exit,y,post,act,h⟩ := sent.action g.verified stack site cmd allowed reply
    obtain ⟨z,tail,last⟩ := ih h rest
    rw [LinuxExec.place_next start (Isa.fetch_some get).1] at tail
    exact ⟨z,.cons before act tail,last⟩

/-- Execute the final outer RET after the last row. Neither stack word is
replaced by a source PC. -/
theorem Installed.finish (g : Installed bs id start code stage) (stack : Stack w)
    (entry : Entry w x) (rel : Rel w x s x) (path : Trace true code 0 s code.length t es)
    (contract : Contract service es) {out : NamedScalar.State n}
    (homes : n ≤ 26) (result : NamedScalar.view n t = out) :
    ∃ y, Steps bs w service [] start x returnIP y es ∧ Returned w x out y := by
  obtain ⟨u,run,h⟩ := g.trace stack path rel contract.fragment
  have done := run.trans (.silent (SimdGuest.Host.ret g.ret h.toEntry))
  rw [List.append_nil] at done
  exact ⟨_,done,h.returned entry homes result⟩

end FormLang.Stage2.HostPort
