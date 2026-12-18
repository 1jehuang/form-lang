import FormLang.Sys.Exec

/-!
# Per-tenant invocation traces

The trusted ingress chooses the lane from the authenticated caller, not a
request field. Epochs are one-shot, including cancellation. A tenant reserves
its own fuel. A stale or unaffordable call leaves its lane unchanged. This is
an untimed API property: the observer sees its own receipts and final account,
not other tenants' response lengths, elapsed time or scheduler decisions.
The byte interpreter is an explicit parameter, with no shared state or oracle.
-/
namespace FormLang.Sys.KService

structure Account where
  epoch : Nat
  fuel : Nat
  deriving DecidableEq, Repr

structure Request where
  owner : Nat
  epoch : Nat
  input : UInt8
  code : List UInt8
  cancel : Bool := false
  deriving Repr

inductive Response where
  | rejected | cancelled | invalid | result (value : UInt8)
  deriving DecidableEq, Repr

abbrev Engine := UInt8 → List UInt8 → Option UInt8
abbrev Bank := Nat → Account

/-- Charge the full submitted length even if an illegal instruction is seen.
`cancel` revokes an unused ticket, not an in-flight CPU interrupt. -/
def dispatch (vm : Engine) (a : Account) (q : Request) : Response × Account :=
  if q.epoch ≠ a.epoch ∨ a.epoch ≥ 2^64-1 then (.rejected,a)
  else if q.cancel then (.cancelled,⟨a.epoch+1,a.fuel⟩)
  else if q.code.length > 256 ∨ q.code.length > a.fuel then (.rejected,a)
  else ((vm q.input q.code).elim .invalid Response.result,
    ⟨a.epoch+1,a.fuel-q.code.length⟩)

def applyOne (vm : Engine) (s : Bank) (q : Request) : Response × Bank :=
  let out := dispatch vm (s q.owner) q
  (out.1,fun i => if i = q.owner then out.2 else s i)

def observe (vm : Engine) (i : Nat) (s : Bank) : List Request → List Response × Account
  | [] => ([],s i)
  | q::qs =>
    let out := applyOne vm s q
    let tail := observe vm i out.2 qs
    if i = q.owner then (out.1::tail.1,tail.2) else tail

def localTrace (vm : Engine) (a : Account) : List Request → List Response × Account
  | [] => ([],a)
  | q::qs =>
    let out := dispatch vm a q
    let tail := localTrace vm out.2 qs
    (out.1::tail.1,tail.2)

theorem purge (vm : Engine) (i : Nat) (s : Bank) (qs : List Request) :
    observe vm i s qs = localTrace vm (s i) (qs.filter fun q => i == q.owner) := by
  induction qs generalizing s with
  | nil => rfl
  | cons q qs ih =>
    rw [observe]
    simp only [ih]
    by_cases e : i = q.owner <;> simp [e, applyOne, localTrace]

theorem noninterference (vm : Engine) {i : Nat} {s t : Bank} {xs ys : List Request}
    (same : s i = t i)
    (visible : xs.filter (fun q => i == q.owner) = ys.filter (fun q => i == q.owner)) :
    observe vm i s xs = observe vm i t ys := by rw [purge,purge,same,visible]

theorem budget (vm : Engine) (a : Account) (q : Request) :
    (dispatch vm a q).2.fuel ≤ a.fuel ∧ a.epoch ≤ (dispatch vm a q).2.epoch := by
  unfold dispatch; repeat' split
  all_goals simp

theorem trace_budget (vm : Engine) (a : Account) (qs : List Request) :
    (localTrace vm a qs).2.fuel ≤ a.fuel ∧ a.epoch ≤ (localTrace vm a qs).2.epoch := by
  induction qs generalizing a with
  | nil => exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | cons q qs ih =>
    have b := budget vm a q
    have t := ih (dispatch vm a q).2
    exact ⟨Nat.le_trans t.1 b.1, Nat.le_trans b.2 t.2⟩

theorem stale (vm : Engine) (a : Account) (q : Request) (h : q.epoch < a.epoch) :
    dispatch vm a q = (.rejected,a) := by simp [dispatch,Nat.ne_of_lt h]

theorem no_replay (vm : Engine) (a : Account) (q : Request) (qs : List Request)
    (ok : (dispatch vm a q).1 ≠ .rejected) :
    dispatch vm (localTrace vm (dispatch vm a q).2 qs).2 q =
      (.rejected,(localTrace vm (dispatch vm a q).2 qs).2) := by
  apply stale
  apply Nat.lt_of_lt_of_le _ (trace_budget vm _ qs).2
  unfold dispatch at ok ⊢
  split <;> simp_all
  split <;> simp_all
  split <;> simp_all

end FormLang.Sys.KService
