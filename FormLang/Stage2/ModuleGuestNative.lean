import FormLang.Stage2.ModuleGuestLinux
import FormLang.Stage2.ModuleGuestResult
import FormLang.Stage2.ProofGate

/-! The guest output as observed after RET. The whole normalized mailbox
remains readable in the same RAM window, not merely in the mathematical
state that was compiled. The file-to-plan premise is the existing semantic
relation, not a claim that a module command succeeded. -/
namespace FormLang.Stage2.ModuleGuest
open ProofJobs ProofSource SelfHost SelfHost.Stage1
open LinuxExec (State Window Entry view Steps returnIP)
open LinuxSeed (guestWords verify address imageBase)
open ProofGate (From Files)

structure Native (bs : Artifact.Bytes) (w : Window) (x y : State) (p : Plan) : Prop where
  fetched : ∃ t, Invocation bs w x y t ∧ Result p (named w x) t
  status : (view w y).mem 524286 = 0
  size : (view w y).mem 524287 = p.emit.bytes.length
  count : (view w y).mem 524285 = p.n
  bytes : At (view w y).mem 1048576 p.emit.bytes
  out : (named w y).regs R.out = 1048576 + p.emit.bytes.length
  frame : ∀ a, a < guestWords → Outside p a → (view w y).mem a = (view w x).mem a

variable {bs : Artifact.Bytes} {w : Window} {x y : State} {p : Plan} {s t : St}
  {files : Files} {imp root : Cells}

theorem planned (src : From true files p) :
    Planned true p.source.sections.1 p.source.sections.2 p := by
  obtain ⟨_,ok⟩ := src
  rw [ok.parsed.exact]; exact ok

theorem sections (ok : Planned true imp root p) :
    Input p.source.sections.1 p.source.sections.2 s ↔ Input imp root s := by
  rw [ok.parsed.exact]

theorem Invocation.native (call : Invocation bs w x y t) (done : Result p (named w x) t) :
    Native bs w x y p := by
  have room : 1048576 + p.emit.bytes.length ≤ guestWords := by
    have := done.fit; unfold guestWords; omega
  exact ⟨⟨t,call,done⟩,(call.ram _ (by decide)).trans done.status,
    (call.ram _ (by decide)).trans done.size,(call.ram _ (by decide)).trans done.count,
    call.at_mem done.bytes room,(call.regs _).trans done.out,
    fun a bound off => (call.ram a bound).trans (done.frame a off)⟩

theorem Native.steps (done : Native bs w x y p) :
    ∃ start n, address bs 16 = some (imageBase + start) ∧ Steps bs w.env start x returnIP y n := by
  obtain ⟨_,call,_⟩ := done.fetched
  obtain ⟨a,k,_,_,addr,_,_,steps,_⟩ := call.execution
  exact ⟨a,k+1,addr,steps⟩

theorem Native.input (done : Native bs w x y p) (ok : Planned true imp root p)
    (input : Input imp root (named w x)) : Input imp root (named w y) := by
  have span := ok.parsed.span
  simp only [spanOK,budget,ite_true,decide_eq_true_eq,Bool.and_eq_true] at span
  obtain ⟨_,call,out⟩ := done.fetched
  have kept := out.input input
  refine ⟨(call.ram _ (by decide)).trans kept.large,call.at_mem kept.data ?_⟩
  simp only [List.length_append,List.length_cons,List.length_nil,guestWords]; omega

/-- The RAM header selects exactly the planned declaration count and job
stream when passed to the independent bounded decoder. -/
theorem Native.wire (done : Native bs w x y p) (src : From true files p) :
    decode true ((view w y).mem 524285)
      (ProofDriver.read (view w y).mem 1048576 ((view w y).mem 524287)) = some p.emit := by
  rw [done.count,done.size,ProofDriver.read_eq done.bytes]
  exact (planned src).wire.mpr rfl

theorem Native.unique {z : State} {start n : Nat} (done : Native bs w x y p)
    (ok : verify bs = true) (addr : address bs 16 = some (imageBase + start))
    (steps : Steps bs w.env start x returnIP z n) : y = z := by
  obtain ⟨_,call,_⟩ := done.fetched
  exact (call.endpoint ok addr steps (.inl rfl)).2

end FormLang.Stage2.ModuleGuest
