import FormLang.Architecture.ServicePilotTickHistory
import FormLang.Architecture.ServicePilotTickWork

/-! An arbitrary finite logical event history, including a stopped serial
window. Only admitted calls consume a plan. A call returning after zero,
one or two projected timers supplies its actual raw output to the next
placement. Neither boot nor serial controllers are stepped here. -/
namespace FormLang.Architecture.ServicePilotTickWindow
open Backend.X64 (XSt W64)
open Sys.KService Sys.KServiceMailbox
open BootByteWalk (Bytes)
open ServicePilotHistory (Schedule expected bytes)
open ServicePilotInitialArena (Reset Clean)
open ServicePilotBootWindow (port start inputsOf outputsOf)
open ServicePilotMailExamples (boot embedded embedded_calls)
open ServicePilotMailbox (calls replies ordered)
open ServicePilotRecurring (counter Cleared)
open ServicePilotTickHistory (Plans Chain)
open ServicePilotTickReady (Ready)

structure Body (ram : Bytes) (x : XSt) (f : Schedule) (plans : Plans) (es : List Event)
    (mid y : XSt) (n d : Nat) : Prop where
  first : ∃ k a, Chain ram f plans 0 x (calls boot embedded) (replies boot embedded) mid k a ∧
    ∃ l b, Chain ram f plans 4 mid (calls port es) (replies port es) y l b ∧ n = k+l ∧ d = a+b
  history : Chain ram f plans 0 x (inputsOf es) (outputsOf es) y n d
  guard : counter mid = 4
  clean : Cleared mid ∧ Cleared y
  count : counter y = 4 + (calls port es).length
  limit : counter y ≤ 10
  guest : n ≤ 95 * bytes (inputsOf es) + 78 * counter y
  dispatches : d ≤ 2 * counter y
  work : n + 11283 * (1 + counter y) + 21 * d ≤ 198653

structure Run (ram : Bytes) (x : XSt) (f : Schedule) (plans : Plans) (es : List Event)
    (w mid y : XSt) (n d : Nat) : Prop where
  reset : Reset ram x w
  initial : Clean ram (start ram x w)
  first : ∃ k a, Chain ram f plans 0 (start ram x w) (calls boot embedded) (replies boot embedded) mid k a ∧
    ∃ l b, Chain ram f plans 4 mid (calls port es) (replies port es) y l b ∧ n = k+l ∧ d = a+b
  history : Chain ram f plans 0 (start ram x w) (inputsOf es) (outputsOf es) y n d
  guard : counter mid = 4
  clean : Cleared mid ∧ Cleared y
  count : counter y = 4 + (calls port es).length
  limit : counter y ≤ 10
  guest : n ≤ 95 * bytes (inputsOf es) + 78 * counter y
  dispatches : d ≤ 2 * counter y
  work : n + 11283 * (1 + counter y) + 21 * d ≤ 198653

variable {ram : Bytes} {x w mid y : XSt} {f : Schedule} {plans : Plans}
  {es : List Event} {n d : Nat}

private theorem length (es : List Event) :
    (inputsOf es).length = 4 + (calls port es).length := by
  rw [inputsOf,List.length_append,embedded_calls]

/-- Start the charged history directly at the raw state returned by startup. -/
theorem from_ready (ready : Ready ram x) (zero : counter x = 0)
    (f : Schedule) (plans : Plans) (es : List Event) :
    ∃ mid y n d, Body ram x f plans es mid y n d := by
  obtain ⟨ten,_,small,answers⟩ := ServicePilotTickWork.bounds es
  obtain ⟨y,n,d,h⟩ := ServicePilotTickHistory.total ready f plans 0 small
  rw [answers] at h
  have fit : counter x < W64 := by rw [zero]; decide
  obtain ⟨r,_,_,limit⟩ := h.result ready fit
  have cnt : counter y = (inputsOf es).length := by
    rw [r.count,zero,Nat.zero_add,Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt ten (by decide))]
  have nonempty := List.ne_nil_of_length_pos (show 0 < (inputsOf es).length by rw [length]; omega)
  have cost := ServicePilotTickWork.cost (as := inputsOf es) (bs := [])
    (List.append_nil _).symm n d r.cost.1 limit
  obtain ⟨mid,us,vs,k,l,a,b,left,right,_,hn,hd⟩ :=
    ServicePilotTickHistory.Chain.split (as := calls boot embedded) (bs := calls port es) h
  obtain ⟨head,mready,_,_⟩ := left.result ready fit
  have guard : counter mid = 4 := by rw [head.count,zero,embedded_calls]; rfl
  have clean := head.clean (List.ne_nil_of_length_pos (by rw [embedded_calls]; decide))
  have rest := (right.result mready (by rw [guard]; decide)).1
  rw [head.answers,← (ordered boot embedded).2] at left
  rw [rest.answers,← (ordered port es).2,embedded_calls,Nat.zero_add] at right
  refine ⟨mid,y,n,d,⟨k,a,left,l,b,right,hn,hd⟩,h,guard,
    ⟨clean,r.clean nonempty⟩,cnt.trans (length es),?_,?_,?_,?_⟩
  · rw [cnt]; exact ten
  · rw [cnt]; exact r.cost.1
  · rw [cnt]; exact limit
  · rw [cnt]; exact cost.1

/-- The prefix can start at the very same reset as an unpreempted history. -/
theorem from_reset (reset : Reset ram x w) (initial : Clean ram (start ram x w))
    (f : Schedule) (plans : Plans) (es : List Event) :
    ∃ mid y n d, Run ram x f plans es w mid y n d := by
  obtain ⟨mid,y,n,d,h⟩ := from_ready (ServicePilotTickReady.boot reset initial) initial.zero f plans es
  exact ⟨mid,y,n,d,reset,initial,h.first,h.history,h.guard,h.clean,h.count,h.limit,
    h.guest,h.dispatches,h.work⟩

theorem run (ram : Bytes) (x : XSt) (f : Schedule) (plans : Plans) (es : List Event) :
    ∃ w mid y n d, Run ram x f plans es w mid y n d := by
  obtain ⟨w,reset,initial⟩ := ServicePilotInitialArena.boot ram x
  exact ⟨w,from_reset reset initial f plans es⟩

/-- The exact raw machine and both costs at every split, before any later
probe or call. A zero-length prefix is legal. -/
theorem Body.cut {as bs : List Request} (h : Body ram x f plans es mid y n d)
    (ready : Ready ram x) (zero : counter x = 0)
    (pick : inputsOf es = as ++ bs) :
    ∃ prev k a l b,
      Chain ram f plans 0 x as (as.map expected) prev k a ∧
      Chain ram f plans as.length prev bs (bs.map expected) y l b ∧
      n = k+l ∧ d = a+b ∧ Ready ram prev ∧ counter prev = as.length ∧
      (as ≠ [] → ServicePilotReentry.Local prev ∧ Cleared prev) ∧
      k ≤ 95 * bytes as + 78 * as.length ∧ a ≤ 2 * as.length := by
  have history := h.history
  rw [pick] at history
  obtain ⟨prev,us,vs,k,l,a,b,left,right,_,hn,hd⟩ := history.split
  obtain ⟨r,p,cache,limit⟩ := left.result ready (by rw [zero]; decide)
  have size := (ServicePilotTickWork.bounds es).1
  rw [pick,List.length_append] at size
  have fit : as.length < W64 := Nat.lt_of_le_of_lt (by omega : as.length ≤ 10) (by decide)
  have cnt : counter prev = as.length := by
    rw [r.count,zero,Nat.zero_add,Nat.mod_eq_of_lt fit]
  have rest := (right.result p (by rwa [cnt])).1
  rw [r.answers] at left
  rw [rest.answers,Nat.zero_add] at right
  exact ⟨prev,k,a,l,b,left,right,hn,hd,p,cnt,fun ne => ⟨cache ne,r.clean ne⟩,r.cost.1,limit⟩

theorem Run.cut {as bs : List Request} (h : Run ram x f plans es w mid y n d)
    (pick : inputsOf es = as ++ bs) :
    ∃ prev k a l b,
      Chain ram f plans 0 (start ram x w) as (as.map expected) prev k a ∧
      Chain ram f plans as.length prev bs (bs.map expected) y l b ∧
      n = k+l ∧ d = a+b ∧ Ready ram prev ∧ counter prev = as.length ∧
      (as ≠ [] → ServicePilotReentry.Local prev ∧ Cleared prev) ∧
      k ≤ 95 * bytes as + 78 * as.length ∧ a ≤ 2 * as.length := by
  have body : Body ram (start ram x w) f plans es mid y n d :=
    ⟨h.first,h.history,h.guard,h.clean,h.count,h.limit,h.guest,h.dispatches,h.work⟩
  exact body.cut (ServicePilotTickReady.boot h.reset h.initial) h.initial.zero pick

#print axioms from_ready
#print axioms from_reset
#print axioms run
#print axioms Body.cut
#print axioms Run.cut
end FormLang.Architecture.ServicePilotTickWindow
