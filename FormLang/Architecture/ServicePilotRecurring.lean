import FormLang.Architecture.ServicePilotNormal
import FormLang.Architecture.ServicePilotLoadedText
import FormLang.Architecture.ServicePilotResetRetention
import FormLang.Architecture.ServicePilotRestoreRaw

/-! One ELF load followed by repeated normal invocations. The same raw word
memory crosses each return, with the hardware-updated table slots mapped
back at their physical offsets. Only a new payload and CALL return slot are
written by the trusted ingress between invocations. The read-only text and
TSS snapshots are parameters of the projection, not fresh loads into RAM.
The cold translation context at each resume is still that of FrameMachine.
There is no asynchronous execution, C controller or timer model here. -/
namespace FormLang.Architecture.ServicePilotRecurring
open Backend.X64 Sys.KService Sys.KInvoke
open BootPair (token)
open BootByteWalk (Bytes)
open Sys.X86Trap (St)
open ServicePilotFrame (DeviceAt)
open ServicePilotFrameMachine (Source)
open ServicePilotLoadedRequest (initial place placed)
open ServicePilotNormal (guest Execution)
open ServicePilotLoadedRun (load)
open ServicePilotRetirement (callee pilot_checks)
open ServicePilotRestoreRaw (raw off)
open ServicePilotReset (suspended)
open ServicePilotWitnessElf (pilot)
open Guest.Low.Wrapper (response)

/-- The layout and the trusted caller continuation can vary by round. -/
structure Layout where
  dt : Nat
  sp : Nat
  ret : Nat
  dev : DeviceAt dt
  lo : 0x117020 + 112 ≤ sp
  hi : sp + 8 ≤ 0x11b020
  align : sp % 16 = 8

def counter (x : XSt) := x.m.mem 0x117018

structure Live (x : XSt) : Prop where
  source : Source pilot x
  peer : x.m.mem (token false + 16) = token true
  vector : x.m.mem 0x117000 = 129

/-- No assumption about initial RAM, even the pilot call counter. -/
private theorem zero (ram : Bytes) (a k : Nat) (lo : 0x117000 ≤ a) (hi : a+k ≤ 0x11c600) :
    BootByteWalk.readLE (load pilot ram) a k = 0 := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    have bss : load pilot ram a = 0 := by
      simp only [load,ServicePilotLoadedRun.pilot_segments,ServicePilotLoadedRun.layout,
        List.foldl_cons,List.foldl_nil,ServicePilotLoadedRun.installed]
      rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left (by omega),ite_eq_right (by omega)]
    rw [BootByteWalk.readLE,bss,ih _ (by omega) (by omega)]; rfl

theorem boot (ram : Bytes) (x : XSt) : Live (initial ram x) ∧ counter (initial ram x) = 0 := by
  obtain ⟨h,p,v⟩ := ServicePilotLoadedRequest.initial_loaded ram x
  exact ⟨⟨.loaded h,p,v⟩,zero ram 0x117018 8 (by decide) (by decide)⟩

variable {x y z out : XSt} {q : Request} {u scratch : St} {mem : Bytes} {gf : Nat → Nat} {n : Nat}

abbrev input (x : XSt) (q : Request) (l : Layout) := place x q l.dt l.sp l.ret

theorem stage (s : Live x) (l : Layout) (small : q.code.length ≤ 256) :
    ServicePilotNormal.Input pilot q (input x q l) ∧ counter (input x q l) = counter x := by
  have p := placed x q l.dt l.sp l.ret l.dev small l.hi
  have lo := l.lo
  have tk : token false = 0x109000 := rfl
  have src : Source pilot (input x q l) := by
    refine s.source.transport ?_ (p.below _ (by omega))
    intro a cell
    have := ServicePilotTableRun.cell_range cell
    exact p.below _ (by omega)
  have stack : ServicePilotCallerFrame.Stack (input x q l) := by
    constructor <;> rw [p.stack]
    · omega
    · exact l.hi
    · exact l.align
  exact ⟨⟨src,(p.below _ (by omega)).trans s.peer,(p.below _ (by omega)).trans s.vector,
    stack,small,p.arg,p.len,p.gas,.inr ⟨l.dt,l.dev,p.ptr⟩,p.payload⟩,p.below _ (by omega)⟩

/-- The same state left by the witnessed finish, before any later placement. -/
structure Cleared (out : XSt) : Prop where
  arena : ∀ a, 0x107000 ≤ a → a < 0x109000 → Scrub.Low.byte out a = 0
  frame : ∀ a, 0x10cf50 ≤ a → a < 0x10d000 → Scrub.Low.byte out a = 0
  token : out.m.mem 0x109000 = 0

private theorem erased (r : ServicePilotNormal.Result q x out) (old : Nat → Nat) :
    Cleared (raw out old) := by
  refine ⟨fun a lo hi => ?_, fun a lo hi => ?_, (off _ _ (by decide)).trans r.dead⟩
  · exact (ServicePilotRestoreRaw.private_byte out old a (.inl ⟨lo,hi⟩)).trans (r.arena a lo hi)
  · exact (ServicePilotRestoreRaw.private_byte out old a (.inr (.inl ⟨lo,hi⟩))).trans (r.frame a lo hi)

/-- Keep the callee memory separate from later reset writes. -/
private theorem control {v : St}
    (p : ServicePilotRetirement.Endpoint pilot q (guest pilot x u) z)
    (h : ServicePilotRetirement.Completed pilot q (guest pilot x u) z v mem gf out) (a : Nat)
    (ok : a = token false + 8 ∨ a = token false + 16 ∨ 0x117000 ≤ a) :
    (callee pilot mem v z gf).m.mem a = (guest pilot x u).m.mem a := by
  have tk : token false = 0x109000 := rfl
  have off' : ServicePilotDeliveredAD.OffTables a := by
    intro t; cases t <;> simp only [ServicePilotDenied.TableByte, Sys.KBootPages.root] <;> omega
  refine (h.terminal.memory a off' (by unfold BootInterrupt.current; omega) (by omega)).trans ?_
  rcases ok with rfl | rfl | hi
  · exact p.root
  · exact p.peer
  · exact p.controller a hi

private theorem resumeBounds (c : ServicePilotRetirement.Context x) (h : suspended y = suspended x) :
    0x117020+64 ≤ suspended y ∧ suspended y+56 ≤ 0x11b020 ∧ suspended y%16 = 8 := by
  rw [h]; exact ⟨c.room,c.limit,c.align⟩

/-- Keep the terminal state syntactically identical to the fields of
`Terminal`. Expanding the callee under the machine projections here makes
the kernel evaluate the interrupt frame and all its translation fills. -/
private theorem atEnd_retained {b : ByteArray} {src : XSt}
    (ok : ServicePilotRetirement.Checks b)
    (c : ServicePilotRetirement.Context src)
    (t : ServicePilotExitBridge.Terminal b x u gf)
    (ptr : suspended x = suspended src)
    (r : ServicePilotRetirement.Returned b q src (ServicePilotExitBridge.atEnd x u gf) z out) :
    ServicePilotResetRetention.Retained b (ServicePilotExitBridge.atEnd x u gf) out := by
  have bounds := resumeBounds c (t.suspended.trans ptr)
  exact ServicePilotResetRetention.retained ok t.live t.psc t.cpl t.sp
    bounds.1 bounds.2.1 bounds.2.2 r

theorem retained_at {b q x z v mem gf out}
    (ok : ServicePilotRetirement.Checks b)
    (c : ServicePilotRetirement.Context x)
    (p : ServicePilotRetirement.Endpoint b q x z)
    (h : ServicePilotRetirement.Completed b q x z v mem gf out) :
    ServicePilotResetRetention.Retained b (callee b mem v z gf) out :=
  atEnd_retained ok c h.terminal (p.controller 0x117010 (by decide)) h.returned

private theorem endpoint {b : ByteArray} (r : ServicePilotGuestDecode.Run b q x z n) :
    ServicePilotRetirement.Endpoint b q x z :=
  ⟨r.int, r.ready, r.stack, r.cr3, r.preserved _ (by decide), r.preserved _ (by decide),
    fun a ha => r.preserved a (by omega), r.answer, r.canonical⟩

theorem retained {b : ByteArray} (ok : ServicePilotRetirement.Checks b)
    (e : Execution b q x scratch mem gf u z out n) :
    ServicePilotResetRetention.Retained b (callee b mem u z gf) out := by
  exact retained_at ok e.start.context (endpoint e.run) e.exit

private theorem increment (h : ServicePilotResetRetention.Retained pilot y out)
    (vec : y.m.mem 0x117000 = 129) (eq : counter y = counter x) :
    counter (raw out x.m.mem) = (counter x + 1) % W64 := by
  have inc := h.counter
  rw [ite_eq_left vec] at inc
  exact (off _ _ (by decide)).trans (inc.trans (congrArg (fun v => (v+1)%W64) eq))

/-- The terminal trap state need not be the one used to start the guest. -/
theorem reuse_at {q x scratch u z v mem gf out}
    (a : ServicePilotNormal.Started pilot q x scratch u)
    (p : ServicePilotRetirement.Endpoint pilot q (guest pilot x u) z)
    (h : ServicePilotRetirement.Completed pilot q (guest pilot x u) z v mem gf out)
    (r : ServicePilotNormal.Result q x out) :
    Live (raw out x.m.mem) ∧ Cleared (raw out x.m.mem) ∧
    counter (raw out x.m.mem) = (counter x + 1) % W64 := by
  have c := a.context
  have keep := retained_at pilot_checks c p h
  have vec : (callee pilot mem v z gf).m.mem 0x117000 = 129 :=
    (control p h _ (.inr (.inr (by decide)))).trans c.vector
  refine ⟨⟨⟨ServicePilotRestoreRaw.byteTables keep.tables _,?_⟩,?_,?_⟩,erased r _,?_⟩
  · exact (off _ _ (by decide)).trans (keep.root.trans ((control p h _ (.inl rfl)).trans (c.root.trans a.job)))
  · exact (off _ _ (by decide)).trans (keep.peer.trans ((control p h _ (.inr (.inl rfl))).trans c.peer))
  · exact (off _ _ (by decide)).trans (keep.vector.trans vec)
  · exact increment keep vec ((control p h 0x117018 (.inr (.inr (by decide)))).trans
      ((a.prepared.controller 0x117018 (by decide)).trans a.saved.counter))

theorem reuse (e : Execution pilot q x scratch mem gf u z out n) :
    Live (raw out x.m.mem) ∧ Cleared (raw out x.m.mem) ∧
    counter (raw out x.m.mem) = (counter x + 1) % W64 :=
  reuse_at e.start (endpoint e.run) e.exit e.result

#print axioms retained_at
#print axioms reuse_at
#print axioms boot
#print axioms stage
#print axioms retained
#print axioms reuse

end FormLang.Architecture.ServicePilotRecurring
