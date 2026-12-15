import FormLang.Architecture.ServicePilotInitialArena
import FormLang.Architecture.ServicePilotOneLoad
import FormLang.Architecture.ServicePilotMailExamples

/-! A single normal-path history across the pilot's two logical devices.
The first wipe ends at the pending RET. As in InitialArena, the vector-6 and
vector-32 probes are outside this projection. Boot and serial are the event
schedules, not an execution of C. Only the logical account is fresh at the
serial boundary. There is no new physical machine, reset or ELF load there.
The counters below measure the modeled guest and reset slices, not time. -/
namespace FormLang.Architecture.ServicePilotBootWindow
open Backend.X64 (XSt W64)
open Sys.KService Sys.KServiceMailbox
open Sys.KServiceABI (Words)
open Sys.KServiceWindow (Packet Window transfers request)
open BootByteWalk (Bytes)
open ServicePilotHistory (Schedule History bytes expected)
open ServicePilotRecurring (Live Cleared counter)
open ServicePilotInitialArena (Reset Clean)
open ServicePilotLoadedRequest (initial)
open ServicePilotRestoreRaw (raw)
open ServicePilotMailbox (calls replies admission ordered debit fuel)
open ServicePilotMailExamples (boot embedded serial regular maximum embedded_calls)
open ServicePilotMailWindow (events realizes)

abbrev start (ram : Bytes) (x w : XSt) := raw w (initial ram x).m.mem

def port : Device := ⟨serial,.empty,.empty⟩
def offered (ps : List Packet) := events serial ps
abbrev inputsOf (es : List Event) := calls boot embedded ++ calls port es
abbrev outputsOf (es : List Event) := replies boot embedded ++ replies port es
def inputs (ps : List Packet) := inputsOf (offered ps)
def outputs (ps : List Packet) := outputsOf (offered ps)

/-- The six successful echoes consume all credit, even for malformed packets.
No later schedule can append another guest call or change the account. -/
structure Exchange (ps : List Packet) (u : Words) : Prop where
  window : Window serial ps (committedReceipts port (offered ps)) u
  frames : committedFrames port (offered ps) = ps.map request
  final : (offered ps).foldl act port = ⟨u,.empty,.empty⟩
  exhausted : u.slots.toNat = 0 ∧ u.aSlots.toNat = 0
  bound : 5 + transfers ps ≤ 1649
  cutoff : ∀ es, calls port (offered ps ++ es) = calls port (offered ps) ∧
    ((offered ps ++ es).foldl act port).words = u ∧
    ∀ i, Sys.KServiceAckWire.serial ((offered ps ++ es).foldl act port) i = none

theorem exchange {ps : List Packet} (six : ps.length = 6) : ∃ u, Exchange ps u := by
  obtain ⟨rs,u,win,_,zero,credit,bound⟩ := Sys.KServiceWindow.pilot serial ps six rfl rfl
  obtain ⟨endState,frames,log⟩ := realizes win (by rw [six]; exact Nat.le_refl _)
    (by rw [six]; exact Nat.le_refl _) (by decide)
  change (offered ps).foldl act port = _ at endState
  subst rs
  refine ⟨u,win,frames,endState,⟨zero,credit⟩,bound,?_⟩
  intro es
  obtain ⟨empty,same,_,quiet⟩ := Sys.KServiceWindow.cutoff u zero es
  rw [ServicePilotMailbox.calls_append,List.foldl_append,endState]
  have no : calls ⟨u,.empty,.empty⟩ es = [] := by
    rw [calls,ServicePilotMailbox.selected,empty]; rfl
  rw [no,List.append_nil]
  exact ⟨rfl,same,fun i => (quiet i).1⟩

/-- Any finite serial event trace, even one stopped before the next commit.
Keep the exact intermediate machine and the combined invocation history
without assuming completion of a serial exchange. -/
structure Prefix (ram : Bytes) (x : XSt) (f : Schedule) (es : List Event)
    (w mid y : XSt) (k l : Nat) : Prop where
  reset : Reset ram x w
  initial : Clean ram (start ram x w)
  first : History ram f 0 (start ram x w) (calls boot embedded) (replies boot embedded) mid k
  guard : counter mid = 4
  second : History ram f 4 mid (calls port es) (replies port es) y l
  history : History ram f 0 (start ram x w) (inputsOf es) (outputsOf es) y (k+l)
  clean : Cleared mid ∧ Cleared y
  count : counter y = 4 + (calls port es).length
  limit : counter y ≤ 10
  guest : k+l ≤ 95 * bytes (inputsOf es) + 78 * counter y
  work : k+l + 11283 * (1 + counter y) ≤ 198233

/-- A completed six-frame exchange specializes the same invocation history. -/
structure Run (ram : Bytes) (x : XSt) (f : Schedule) (ps : List Packet) (u : Words)
    (w mid y : XSt) (k l : Nat) : Prop extends Prefix ram x f (offered ps) w mid y k l where
  protocol : Exchange ps u

-- Inherited fields support r.history but not the original Run.history r syntax.
namespace Run
namespace Projection
variable {ram : Bytes} {x : XSt} {f : Schedule} {ps : List Packet} {u : Words}
  {w mid y : XSt} {k l : Nat} (self : Run ram x f ps u w mid y k l)
abbrev reset := self.toPrefix.reset
abbrev initial := self.toPrefix.initial
abbrev first := self.toPrefix.first
abbrev guard := self.toPrefix.guard
abbrev second := self.toPrefix.second
abbrev history : History ram f 0 (start ram x w) (inputs ps) (outputs ps) y (k+l) := self.toPrefix.history
abbrev clean := self.toPrefix.clean
abbrev count := self.toPrefix.count
abbrev limit := self.toPrefix.limit
abbrev guest : k+l ≤ 95 * bytes (inputs ps) + 78 * counter y := self.toPrefix.guest
abbrev work := self.toPrefix.work
end Projection
export Projection (reset initial first guard second history clean count limit guest work)
end Run

variable {ram : Bytes} {x w mid y : XSt} {f : Schedule} {ps : List Packet} {u : Words}
  {es : List Event} {k l : Nat}

private theorem resources (es : List Event) :
    (inputsOf es).length ≤ 10 ∧ bytes (inputsOf es) ≤ 772 := by
  obtain ⟨h,_⟩ := debit boot embedded
  obtain ⟨t,bound⟩ := debit port es
  rw [show fuel boot = 260 from rfl] at h
  rw [show fuel port = 512 from rfl] at t
  rw [show port.words.slots.toNat = 6 from rfl] at bound
  have total : bytes (inputsOf es) = bytes (calls boot embedded) + bytes (calls port es) := by
    rw [inputsOf,bytes,List.map_append,List.sum_append]; rfl
  rw [inputsOf,List.length_append,embedded_calls,← inputsOf]
  omega

private theorem counts {as bs : List Request} {rs : List Response} {n : Nat}
    (h : History ram f 0 x (as ++ bs) rs y n) (live : Live x) (zero : counter x = 0)
    (limit : (as ++ bs).length ≤ 10) (four : as.length = 4) :
    counter y = 4 + bs.length ∧ counter y ≤ 10 ∧ Cleared y ∧ n ≤ 95 * bytes (as ++ bs) + 78 * counter y := by
  have b := h.result live (by rw [zero]; decide)
  have fit : (as ++ bs).length < W64 := Nat.lt_of_le_of_lt limit (by decide)
  have cnt : counter y = (as ++ bs).length := by
    rw [b.count,zero,Nat.zero_add,Nat.mod_eq_of_lt fit]
  rw [cnt]
  have nonempty : as ++ bs ≠ [] := by
    apply List.ne_nil_of_length_pos
    rw [List.length_append,four]; omega
  exact ⟨by rw [List.length_append,four],limit,b.clean nonempty,b.cost.1⟩

theorem prefix_run (ram : Bytes) (x : XSt) (f : Schedule) (es : List Event) :
    ∃ w mid y k l, Prefix ram x f es w mid y k l := by
  obtain ⟨w,reset,c⟩ := ServicePilotInitialArena.boot ram x
  have small : ∀ q ∈ inputsOf es, q.code.length ≤ 256 := by
    intro q h
    rcases List.mem_append.mp h with a | a
    · exact (admission boot embedded).small q a
    · exact (admission port es).small q a
  obtain ⟨y,n,h⟩ := History.total ram f 0 c.live small
  have answers : (inputsOf es).map expected = outputsOf es := by
    rw [inputsOf,List.map_append,outputsOf,(ordered boot embedded).2,(ordered port es).2]
  rw [answers] at h
  obtain ⟨limit,spent⟩ := resources es
  obtain ⟨cnt,cap,clear,guest⟩ := counts (as := calls boot embedded) (bs := calls port es)
    h c.live c.zero limit embedded_calls
  have work : n + 11283 * (1 + counter y) ≤ 198233 := by
    change n ≤ 95 * bytes (inputsOf es) + 78 * counter y at guest
    omega
  unfold inputsOf at h
  obtain ⟨mid,rs,ts,k,l,left,right,_,rfl⟩ := h.split
  have a := left.result c.live (by rw [c.zero]; decide)
  have guard : counter mid = 4 := by rw [a.count,c.zero,embedded_calls]; rfl
  have clean := a.clean (List.ne_nil_of_length_pos (by rw [embedded_calls]; decide))
  have b := right.result a.live (by rw [guard]; decide)
  rw [a.answers,← (ordered boot embedded).2] at left
  rw [b.answers,← (ordered port es).2,embedded_calls] at right
  exact ⟨w,mid,y,k,l,reset,c,left,guard,right,h,⟨clean,clear⟩,cnt,cap,guest,work⟩

theorem execute (ram : Bytes) (x : XSt) (f : Schedule) (six : ps.length = 6) :
    ∃ u w mid y k l, Run ram x f ps u w mid y k l := by
  obtain ⟨u,ex⟩ := exchange six
  obtain ⟨w,mid,y,k,l,h⟩ := prefix_run ram x f (offered ps)
  exact ⟨u,w,mid,y,k,l,h,ex⟩

/-- The decoder, its complete prefix theorem, warm supervisor restore and
counted scrub all refer to the same call. The index counts admitted
invocations, not polls. -/
abbrev CallAt (ram : Bytes) (x : XSt) (f : Schedule) (w y : XSt) (n : Nat)
    (as : List Request) (q : Request) (bs : List Request) : Prop :=
    let s := f as.length
    ∃ prev next a b c v z out m,
      History ram f 0 (start ram x w) as (as.map expected) prev a ∧
      ServicePilotOneLoad.Call ram s prev q next b v z out m ∧
      History ram f (as.length+1) next bs (bs.map expected) y c ∧
      n = a+(b+c) ∧ counter prev = as.length ∧
      Backend.X64.Guest.Low.Wrapper.response next = expected q ∧
      (as ≠ [] → ServicePilotReentry.Resumed prev (ServicePilotRecurring.input prev q s.layout) v) ∧
      (∀ p, 0x107000+8*q.code.length ≤ p → p < 0x109000 →
        Backend.X64.Scrub.Low.byte (ServicePilotNormal.guest ServicePilotWitnessElf.pilot
          (ServicePilotRecurring.input prev q s.layout) v) p = 0) ∧ Cleared next

/-- Pick any invoked request in either phase, even in a stopped trace. -/
theorem Prefix.at_call {as bs : List Request} {q : Request}
    (h : Prefix ram x f es w mid y k l) (pick : inputsOf es = as ++ q :: bs) :
    CallAt ram x f w y (k+l) as q bs := by
  unfold CallAt
  intro s
  have all := h.history
  rw [pick] at all
  obtain ⟨prev,next,us,vs,a,b,c,v,z,out,m,left,call,right,_,sum,warm,tail,clean⟩ :=
    ServicePilotOneLoad.at_call all h.initial.text h.initial.live h.initial.arena
  have limit := (resources es).1
  rw [pick,List.length_append,List.length_cons] at limit
  have small : as.length < W64 := Nat.lt_of_le_of_lt (show as.length ≤ 10 by omega) (by decide)
  have before := left.result h.initial.live (by rw [h.initial.zero]; decide)
  have count : counter prev = as.length := by
    rw [before.count,h.initial.zero,Nat.zero_add,Nat.mod_eq_of_lt small]
  rw [Nat.zero_add] at call right warm tail
  have step : ServicePilotHistory.Round ram s prev q next b :=
    ⟨v,z,out,m,call.execution,call.rawState,call.cost⟩
  have after := right.result step.returned.live (by rw [step.returned.count]; exact Nat.mod_lt _ (by decide))
  rw [before.answers] at left
  rw [after.answers] at right
  exact ⟨prev,next,a,b,c,v,z,out,m,left,call,right,sum,count,step.returned.answer,warm,tail,clean⟩

theorem Run.at_call {as bs : List Request} {q : Request}
    (h : Run ram x f ps u w mid y k l) (pick : inputs ps = as ++ q :: bs) :
    CallAt ram x f w y (k+l) as q bs :=
  h.toPrefix.at_call pick

/-- Cut the serial trace at any event boundary. The suffix uses the actual
raw return and the continuing mailbox. With no calls before the cut, the
cleared machine is still the one returned by the boot history. -/
theorem Prefix.at_cut {as bs : List Event}
    (h : Prefix ram x f (as ++ bs) w mid y k l) :
    let d := as.foldl act port
    ∃ z a b, History ram f 4 mid (calls port as) (replies port as) z a ∧
      History ram f (counter z) z (calls d bs) (replies d bs) y b ∧
      l = a+b ∧ counter z = 4 + (calls port as).length ∧ Cleared z := by
  intro d
  have serial := h.second
  rw [ServicePilotMailbox.calls_append] at serial
  obtain ⟨z,rs,ts,a,b,left,right,_,sum⟩ := serial.split
  have ready := h.first.result h.initial.live (by rw [h.initial.zero]; decide)
  have before := left.result ready.live (by rw [h.guard]; decide)
  have fit : 4 + (calls port as).length < W64 := by
    have bound := (resources as).1
    rw [inputsOf,List.length_append,embedded_calls] at bound
    exact Nat.lt_of_le_of_lt bound (by decide)
  have count : counter z = 4 + (calls port as).length := by
    rw [before.count,h.guard,Nat.mod_eq_of_lt fit]
  have clean : Cleared z := by
    by_cases empty : calls port as = []
    · rw [empty] at left
      cases left
      exact h.clean.1
    exact before.clean empty
  have after := right.result before.live (by rw [count]; exact fit)
  rw [before.answers,← (ordered port as).2] at left
  rw [after.answers,← (ordered d bs).2,← count] at right
  exact ⟨z,a,b,left,right,sum,count,clean⟩

/-- Different serial schedules with the same admitted calls agree on the
raw machines and guest step counts, not necessarily on mailbox state. -/
theorem Prefix.agree {es2 : List Event} {w' mid' y' : XSt} {k' l' : Nat}
    (h : Prefix ram x f es w mid y k l) (r : Prefix ram x f es2 w' mid' y' k' l')
    (same : calls port es = calls port es2) :
    w = w' ∧ mid = mid' ∧ y = y' ∧ k = k' ∧ l = l' := by
  obtain ⟨rfl,_⟩ := Backend.X64.ret_det h.reset.ret h.reset.steps r.reset.steps
  obtain ⟨_,rfl,rfl⟩ := h.first.unique r.first
  have second := h.second
  rw [same] at second
  obtain ⟨_,rfl,rfl⟩ := second.unique r.second
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem Prefix.unique {w' mid' y' : XSt} {k' l' : Nat}
    (h : Prefix ram x f es w mid y k l) (r : Prefix ram x f es w' mid' y' k' l') :
    w = w' ∧ mid = mid' ∧ y = y' ∧ k = k' ∧ l = l' :=
  h.agree r rfl

/-- No choice of response, budget or machine is left after fixing the
inputs and the trusted schedule, even at the account handoff. -/
theorem Run.unique {w' mid' y' : XSt} {k' l' : Nat} {u' : Words}
    (h : Run ram x f ps u w mid y k l) (r : Run ram x f ps u' w' mid' y' k' l') :
    u = u' ∧ w = w' ∧ mid = mid' ∧ y = y' ∧ k = k' ∧ l = l' :=
  ⟨(h.protocol.window.unique r.protocol.window).2,h.toPrefix.unique r.toPrefix⟩

theorem regular_count (h : Run ram x f regular u w mid y k l) : counter y = 7 := by
  rw [h.count,show (calls port (offered regular)).length = 3 from ServicePilotMailExamples.regular_calls]

theorem maximum_count (h : Run ram x f maximum u w mid y k l) : counter y = 6 := by
  rw [h.count,show (calls port (offered maximum)).length = 2 from ServicePilotMailExamples.maximum_calls]

#print axioms exchange
#print axioms prefix_run
#print axioms Prefix.at_call
#print axioms execute
#print axioms Run.at_call
#print axioms Prefix.at_cut
#print axioms Prefix.agree
#print axioms Prefix.unique
#print axioms Run.unique
#print axioms regular_count
#print axioms maximum_count

end FormLang.Architecture.ServicePilotBootWindow
