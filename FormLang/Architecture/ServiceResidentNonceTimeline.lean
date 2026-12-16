import FormLang.Architecture.ServiceResidentNonceTrace
import FormLang.Architecture.ServiceResidentNonceFuture
import FormLang.Architecture.ServiceResidentNonceCombined
import FormLang.Architecture.ServiceResidentNonceExecute
import FormLang.Architecture.ServiceResidentNonceCleanup
import FormLang.Architecture.ServiceResidentNonceMapped

/-! A continuous projected run from the first controller CALL. The same
status cursor crosses the greeting boundary, and the consumed data cursor
includes an IN even when the next store is outside a strict prefix. -/
namespace FormLang.Architecture.ServiceResidentWitnessElf.Nonce
open Backend.X64 ServiceResidentWipe
open ServicePilotWirePoll (Status)

structure Timeline (x : XSt) (ie : Bool) (st d : Status) (n : Nat) (t : State) : Prop where
  actual : launch x ie st d n = some t
  done : Done t
  exact : ∀ k, (∃ v, launch x ie st d k = some v ∧ Done v) ↔ k = n
  past : ∀ k, n < k → launch x ie st d k = none
  cuts : ∀ k, k ≤ n → ∃ v, launch x ie st d k = some v ∧ runAt x ie st d (n-k) v = some t ∧
    (k < n → ¬Done v) ∧ reads v ≤ reads t ∧ cursor v ≤ cursor t ∧
    ∀ alt data, (∀ q, q < reads v → alt q = st q) → (∀ q, q < cursor v → data q = d q) →
      launch x ie alt data k = some v

def price (st : Status) (i j : Nat) (ok : Bool) (c n : Nat) :=
  Hello.price st i true (Traffic.send Hello.bytes).length + cost st i j ok c n +
    if ok ∧ n ≠ 0 then 0 else 20523

def terminal (x : XSt) (p : Prime.S) (v : S) : State :=
  if v.pc = 0x1003da then .refusal p v (Scrub.final resident (returned x p v).r false)
  else .intake p v

variable {x : XSt} {p : Prime.S} {u : Hello.S} {st d : Status} {i j c n : Nat} {v : S} {ok : Bool}

theorem timeline {ie k t} (path : launch x ie st d k = some t) (out : Done t) :
    Timeline x ie st d k t := by
  obtain ⟨fuel,past,cuts⟩ := first path out
  refine ⟨path,out,fuel,past,?_⟩
  intro a le
  obtain ⟨m,h,r,f⟩ := cuts a le
  obtain ⟨lo,hi,_⟩ := stable r
  exact ⟨m,h,r,f,lo,hi,(stable h).2.2⟩

theorem early {ys} (e : Hello.Evidence x p st i false ys u) (set : Prime.Setup x p)
    (ie : Bool) (d : Status) : Timeline x ie st d (Hello.price st i false ys.length)
      (.prior (Hello.terminal x p u false)) := by
  have h := e.combined set ie
  exact timeline (prior_run h.actual) h.done

theorem Result.path (r : Result (Prime.arrive x p) u st d i j ok c n v)
    (e : Hello.Evidence x p st i true (Traffic.send Hello.bytes) u)
    (set : Prime.Setup x p) (ie : Bool) :
    launch x ie st d (Hello.price st i true (Traffic.send Hello.bytes).length + cost st i j ok c n) =
      some (hand x ie p v) := by
  have g := prior_run (d := d) (e.combined set ie).actual
  have pc := (e.endAt.accepted rfl).1
  have eq : enter x (Hello.terminal x p u true) = hand x ie p (start (Prime.arrive x p) u) := by
    simp only [Hello.terminal,ite_true,enter,hand,start,pc]
    rfl
  rw [eq] at g
  exact link g (receive_run r.steps)

theorem Result.timeline (r : Result (Prime.arrive x p) u st d i j ok c n v)
    (e : Hello.Evidence x p st i true (Traffic.send Hello.bytes) u)
    (set : Prime.Setup x p) (ie : Bool)
    (map : ok = false ∨ n = 0 → ServiceResidentBus.Certified (returned x p v) 0x1003da false 20523) :
    Timeline x ie st d (price st i j ok c n) (terminal x p v) := by
  have h := r.path e set ie
  unfold price terminal
  by_cases keep : ok = true ∧ n ≠ 0
  · have next := (r.next keep.1 keep.2).1
    have ne : v.pc ≠ 0x1003da := by rw [next]; decide
    rw [hand,ite_eq_right ne] at h
    rw [ite_eq_left keep,ite_eq_right ne]
    exact Nonce.timeline h next
  · have reject : ok = false ∨ n = 0 := by cases ok <;> simp_all
    have pc := (r.back reject).1
    obtain ⟨last,out,_⟩ := cleaned (ie := ie) (st := st) (d := d) pc (map reject)
    rw [ite_eq_right keep,ite_eq_left pc]
    refine Nonce.timeline (link h last) ?_
    change (Scrub.final resident (returned x p v).r false).out ≠ none
    rw [out]; exact nofun

#print axioms timeline
#print axioms early
#print axioms Result.path
#print axioms Result.timeline
end FormLang.Architecture.ServiceResidentWitnessElf.Nonce
