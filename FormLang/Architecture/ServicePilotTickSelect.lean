import FormLang.Architecture.ServicePilotTickWindow
import FormLang.Architecture.ServicePilotTickAbort
import FormLang.Architecture.ServicePilotTickEquality
import FormLang.Architecture.ServicePilotTickContinuation

/-! Select any invocation from the same mixed-plan history. An expiring
interrupt is an alternative *within* this call. The later calls, successful
return, paid output and serial receipt of the reference are not executed on
the refused path. The budget counts the modeled guest, reset and dispatch
slices, not handler instructions, controller work, polls or elapsed time. -/
namespace FormLang.Architecture.ServicePilotTickSelect
open Backend.X64 (XSt)
open Sys.KService Sys.KServiceMailbox
open BootByteWalk (Bytes)
open ServicePilotHistory (Schedule expected)
open ServicePilotBootWindow (start inputsOf port)
open ServicePilotMailbox (calls)
open ServicePilotTickHistory (Chain Plans)
open ServicePilotTickSwitch (Tick)
open ServicePilotTickWindow (Body)
open ServicePilotTickWindow renaming Run → ChargedWindow
open ServicePilotTickRound (Step Path)
open ServicePilotTickAbort (Abort)
open ServicePilotInvokeSafety (SafeCall entryState)
open ServicePilotReentry (Resumed)
open ServicePilotRecurring (input counter)

variable {ram : Bytes} {f : Schedule} {plans : Plans} {x w mid y : XSt} {es : List Event}
  {n d : Nat} {as bs : List Request} {q : Request}

theorem same_calls {w' mid' y' n' d' es'}
    (h : ChargedWindow ram x f plans es w mid y n d) (r : ChargedWindow ram x f plans es' w' mid' y' n' d')
    (same : calls port es = calls port es') :
    w = w' ∧ mid = mid' ∧ y = y' ∧ n = n' ∧ d = d' := by
  obtain ⟨rfl,_⟩ := Backend.X64.ret_det h.reset.ret h.reset.steps r.reset.steps
  obtain ⟨_,_,a,_⟩ := h.first
  obtain ⟨_,_,b,_⟩ := r.first
  obtain ⟨_,rfl,_,_⟩ := ServicePilotTickEquality.unique a b
  have history := h.history
  rw [inputsOf,same] at history
  exact ⟨rfl,rfl,(ServicePilotTickEquality.unique history r.history).2⟩

/-- For the selected occurrence (even when request values repeat), expose
both its planned return and a refusal after any three admissible gaps.
The reset after the selected invocation is not counted on the latter. -/
theorem body_at_call (h : Body ram x f plans es mid y n d)
    (ready : ServicePilotTickReady.Ready ram x) (zero : counter x = 0)
    (pick : inputsOf es = as ++ q :: bs) :
    let s := f as.length
    ∃ prev after k a b e l g,
      Chain ram f plans 0 x as (as.map expected) prev k a ∧
      Step ram s (plans as.length) prev q after b e ∧
      Chain ram f plans (as.length+1) after bs (bs.map expected) y l g ∧
      n = k+(b+l) ∧ d = a+(e+g) ∧ counter prev = as.length ∧
      ∃ next u z out m, ∃ c : SafeCall ram s prev q next b u z out m,
        Path c (plans as.length m) after ∧ e = (plans as.length m).count ∧
        (as ≠ [] → Resumed prev (input prev q s.layout) u) ∧
        (∀ p, 0x107000+8*q.code.length ≤ p → p < 0x109000 →
          Backend.X64.Scrub.Low.byte (entryState s prev q u) p = 0) ∧
        ∀ (first second : Tick) (irr : Nat → Bool), irr 0 = true →
          ∀ i j t, i+j+t ≤ m → ∃ o, Abort c first second irr i j t o ∧
            k + (i+j+t+1) + 11283 * (1+as.length) + 21 * (a+2) ≤ 198653 ∧ a+2 ≤ 20 := by
  obtain ⟨prev,k,a,_,_,left,right,hn,hd,ready,cnt,prior,work,cap⟩ := h.cut ready zero pick
  generalize eq : List.map expected (q :: bs) = rs at right
  cases right with
  | @cons _ _ _ after b e _ _ _ l g step tail =>
    rw [List.map_cons] at eq
    rw [← (List.cons.inj eq).2] at tail
    obtain ⟨next,u,z,out,m,c,path,count,warm,zero⟩ := step.entry
    refine ⟨prev,after,k,a,b,e,l,g,left,step,tail,hn,hd,cnt,next,u,z,out,m,c,path,count,
      fun ne => warm (prior ne).1,zero,?_⟩
    intro first second irr raised i j t fit
    obtain ⟨o,stop⟩ := ServicePilotTickAbort.abort c ready.idle first second irr raised i j t fit
    have size := (ServicePilotTickWork.bounds es).1
    rw [pick,List.length_append,List.length_cons] at size
    exact ⟨o,stop,ServicePilotTickWork.interrupted pick k a (i+j+t) work cap stop.work.1,by omega⟩

/-- Apply the adjacent-step rearm result at a split of a single charged history. -/
theorem body_adjacent {q' : Request} (h : Body ram x f plans es mid y n d)
    (ready : ServicePilotTickReady.Ready ram x) (zero : counter x = 0)
    (pick : inputsOf es = as ++ q :: q' :: bs) :
    let i := as.length
    let s := f (i+1)
    ∃ prev after last b a c e,
      Step ram (f i) (plans i) prev q after b a ∧
      Step ram s (plans (i+1)) after q' last c e ∧
      ∃ next u z out m, ∃ call : SafeCall ram s after q' next c u z out m,
        Path call (plans (i+1) m) last ∧ e = (plans (i+1) m).count ∧
        Resumed after (input after q' s.layout) u ∧
        (∀ t j v, j < 4 → v < 512 →
          (entryState s after q' u).m.mem ((Sys.KBootPages.root t+j)*4096+v) =
          after.m.mem ((Sys.KBootPages.root t+j)*4096+8*v)) ∧
        (∀ p, 0x107000+8*q'.code.length ≤ p → p < 0x109000 →
          Backend.X64.Scrub.Low.byte (entryState s after q' u) p = 0) ∧
        (entryState s after q' u).m.mem (BootPair.token false + 40) = 3 := by
  obtain ⟨_,_,_,_,_,_,right,_⟩ := h.cut ready zero pick
  generalize List.map expected (q :: q' :: bs) = rs at right
  cases right with
  | cons a rest =>
    cases rest with
    | cons b _ => exact ⟨_,_,_,_,_,_,_,a,b,ServicePilotTickContinuation.adjacent a b⟩

private theorem windowBody (h : ChargedWindow ram x f plans es w mid y n d) :
    Body ram (start ram x w) f plans es mid y n d :=
  ⟨h.first,h.history,h.guard,h.clean,h.count,h.limit,h.guest,h.dispatches,h.work⟩

theorem at_call (h : ChargedWindow ram x f plans es w mid y n d)
    (pick : inputsOf es = as ++ q :: bs) :
    let s := f as.length
    ∃ prev after k a b e l g,
      Chain ram f plans 0 (start ram x w) as (as.map expected) prev k a ∧
      Step ram s (plans as.length) prev q after b e ∧
      Chain ram f plans (as.length+1) after bs (bs.map expected) y l g ∧
      n = k+(b+l) ∧ d = a+(e+g) ∧ counter prev = as.length ∧
      ∃ next u z out m, ∃ c : SafeCall ram s prev q next b u z out m,
        Path c (plans as.length m) after ∧ e = (plans as.length m).count ∧
        (as ≠ [] → Resumed prev (input prev q s.layout) u) ∧
        (∀ p, 0x107000+8*q.code.length ≤ p → p < 0x109000 →
          Backend.X64.Scrub.Low.byte (entryState s prev q u) p = 0) ∧
        ∀ (first second : Tick) (irr : Nat → Bool), irr 0 = true →
          ∀ i j t, i+j+t ≤ m → ∃ o, Abort c first second irr i j t o ∧
            k + (i+j+t+1) + 11283 * (1+as.length) + 21 * (a+2) ≤ 198653 ∧ a+2 ≤ 20 :=
  body_at_call (windowBody h) (ServicePilotTickReady.boot h.reset h.initial) h.initial.zero pick

theorem adjacent {q' : Request} (h : ChargedWindow ram x f plans es w mid y n d)
    (pick : inputsOf es = as ++ q :: q' :: bs) :
    let i := as.length
    let s := f (i+1)
    ∃ prev after last b a c e,
      Step ram (f i) (plans i) prev q after b a ∧
      Step ram s (plans (i+1)) after q' last c e ∧
      ∃ next u z out m, ∃ call : SafeCall ram s after q' next c u z out m,
        Path call (plans (i+1) m) last ∧ e = (plans (i+1) m).count ∧
        Resumed after (input after q' s.layout) u ∧
        (∀ t j v, j < 4 → v < 512 →
          (entryState s after q' u).m.mem ((Sys.KBootPages.root t+j)*4096+v) =
          after.m.mem ((Sys.KBootPages.root t+j)*4096+8*v)) ∧
        (∀ p, 0x107000+8*q'.code.length ≤ p → p < 0x109000 →
          Backend.X64.Scrub.Low.byte (entryState s after q' u) p = 0) ∧
        (entryState s after q' u).m.mem (BootPair.token false + 40) = 3 :=
  body_adjacent (windowBody h) (ServicePilotTickReady.boot h.reset h.initial) h.initial.zero pick

#print axioms body_at_call
#print axioms body_adjacent
#print axioms same_calls
#print axioms at_call
#print axioms adjacent
end FormLang.Architecture.ServicePilotTickSelect
