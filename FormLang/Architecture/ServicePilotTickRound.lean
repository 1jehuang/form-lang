import FormLang.Architecture.ServicePilotTickPrefix
import FormLang.Architecture.ServicePilotTickComplete
import FormLang.Architecture.ServicePilotTickReady

/-! Zero, one or two continuing IRQ0s during a paid Invoke. Select a pattern
by the number of available guest instructions. The lengths are gaps, not
cycles. In particular an interrupt can occur at the same point twice or
just before RET. A third interrupt does not return a successful round. -/
namespace FormLang.Architecture.ServicePilotTickRound
open Backend.X64 Sys.KService
open BootByteWalk (Bytes)
open Sys.X86Trap (St)
open ServicePilotWitnessElf (pilot)
open ServicePilotLoadedRun (load)
open ServicePilotLiveDecode renaming Trace → Live
open ServicePilotInvokeSafety (SafeCall entryState)
open ServicePilotTickReplay (Segment)
open ServicePilotTickPoint (Point)
open ServicePilotHistory (Setup Returned)
open ServicePilotTickReady (Ready)
open ServicePilotTickSwitch (Tick)
open ServicePilotTickPrefix (One Two one)
open ServicePilotTickComplete (Completion finish)
open ServicePilotTickRaw (result)
open ServicePilotReentry (Local Resumed)
open ServicePilotRecurring (input)

inductive Pattern (m : Nat) where
  | quiet
  | once (a : Tick) (i : Nat) (fit : i ≤ m)
  | twice (a d : Tick) (i j : Nat) (fit : i+j ≤ m)

def Pattern.count {m} : Pattern m → Nat
  | .quiet => 0
  | .once .. => 1
  | .twice .. => 2

theorem Pattern.bound {m} (r : Pattern m) : r.count ≤ 2 := by cases r <;> simp [count]

abbrev Plan := ∀ m, Pattern m
variable {ram : Bytes} {s : ServicePilotHistory.Setup} {q : Request} {u v : St}
  {prev next z out x y w : XSt} {b m k pc credit p n : Nat}
  {call : SafeCall ram s prev q next b u z out m}

/-- The reference execution is used to choose admissible gaps. For an
interrupted path, only the actual resumed return supplies the next heap. -/
def Path (c : SafeCall ram s prev q next b u z out m) (r : Pattern m) (last : XSt) : Prop :=
  match r with
  | .quiet => last = next
  | .once a i _ => ∃ pc y x v, One c a i pc y x v ∧
      ∃ w o, Completion c v 2 pc x i w o ∧ last = result s prev q o
  | .twice a d i j _ => ∃ pc y x v, ∃ first : One c a i pc y x v,
      ∃ p t w x' v', Two first d j p t w x' v' ∧
      ∃ w' o, Completion c v' 1 p x' (i+j) w' o ∧ last = result s prev q o

theorem path (c : SafeCall ram s prev q next b u z out m) (idle : prev.m.mem 0x113000 = 0)
    (r : Pattern m) : ∃ last, Path c r last := by
  cases r with
  | quiet => exact ⟨_,rfl⟩
  | once a i fit =>
    obtain ⟨pc,y,x,v,f⟩ := one c idle a i fit
    obtain ⟨w,o,endState⟩ := finish f.point
    exact ⟨_,pc,y,x,v,f,w,o,endState,rfl⟩
  | twice a d i j fit =>
    obtain ⟨pc,y,x,v,f⟩ := one c idle a i (by omega)
    obtain ⟨p,t,w,x',v',g⟩ := f.two d j fit
    obtain ⟨w',o,endState⟩ := finish g.point
    exact ⟨_,pc,y,x,v,f,p,t,w,x',v',g,w',o,endState,rfl⟩

private theorem resume {o} (start : Ready ram prev) (h : Completion call v credit pc x k w o) :
    let y := result s prev q o
    Ready ram y ∧ Returned s prev q y b ∧ Local y :=
  ⟨start.next call.execution.start.entry.small h.returned h.idle, h.returned, h.cache⟩

theorem Path.post {r : Pattern m} (h : Path call r y) (start : Ready ram prev) :
    Ready ram y ∧ Returned s prev q y b ∧ Local y := by
  cases r with
  | quiet => change y = next at h; subst y; exact start.normal call
  | once =>
    obtain ⟨_,_,_,_,_,_,_,done,rfl⟩ := h
    exact resume start done
  | twice =>
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,done,rfl⟩ := h
    exact resume start done

/-- The safe reference starts on the actual preceding machine. The path
selects the concrete return used by the next caller. -/
structure Step (ram : Bytes) (s : Setup) (plan : Plan) (prev : XSt) (q : Request)
    (y : XSt) (b dispatches : Nat) : Prop where
  start : Ready ram prev
  witness : ∃ next u z out m, ∃ c : SafeCall ram s prev q next b u z out m,
    Path c (plan m) y ∧ dispatches = (plan m).count

variable {plan : Plan} {d : Nat}

theorem step (r : Ready ram prev) (s : Setup) (plan : Plan) (q : Request)
    (small : q.code.length ≤ 256) : ∃ y b d, Step ram s plan prev q y b d := by
  obtain ⟨next,b,u,z,out,m,c⟩ := r.call s q small
  obtain ⟨last,h⟩ := path c r.idle (plan m)
  exact ⟨last,b,_,r,next,u,z,out,m,c,h,rfl⟩

theorem Step.post (a : Step ram s plan prev q y b d) :
    Ready ram y ∧ Returned s prev q y b ∧ Local y ∧ d ≤ 2 := by
  obtain ⟨_,_,_,_,_,_,h,rfl⟩ := a.witness
  obtain ⟨r,z,c⟩ := h.post a.start
  exact ⟨r,z,c,Pattern.bound _⟩

theorem Step.entry (a : Step ram s plan prev q y b d) :
    ∃ next u z out m, ∃ c : SafeCall ram s prev q next b u z out m,
      Path c (plan m) y ∧ d = (plan m).count ∧
      (Local prev → Resumed prev (input prev q s.layout) u) ∧
      ∀ p, 0x107000+8*q.code.length ≤ p → p < 0x109000 →
        Scrub.Low.byte (entryState s prev q u) p = 0 := by
  obtain ⟨next,u,z,out,m,c,path,eq⟩ := a.witness
  exact ⟨next,u,z,out,m,c,path,eq,c.warm,c.tail a.start.zero⟩

#print axioms path
#print axioms step
#print axioms Step.post
#print axioms Step.entry
end FormLang.Architecture.ServicePilotTickRound
