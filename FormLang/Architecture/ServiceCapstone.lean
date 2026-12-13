import FormLang.Architecture.ServiceBounds

/-!
# Paired ingress proof boundary

A public response has one payload and one sentinel. The online verifier
runs `check`; it reads the interrupt budgets from the immutable job records.
The contract is a conjunction over explicitly separated projections, not a
proof that a physical boot produces any particular IRQ schedule. In particular
wall time and guest-independent execution time are not observable guarantees.
-/
namespace FormLang.Architecture.ServiceCapstone
open Backend.X64 Sys KBootPages ServiceCertificate ServicePolicy BootNativeExecution

def ticks (b : Image) (i : Bool) := entry b (root (KBootQuota.job i)+6) 5

def check (b : Image) : Option Receipt.Bytes :=
  if ticks b false = 3 ∧ ticks b true = 3 then serviceWire b else none

theorem accepted {b uart} (h : check b = some uart) :
    checkedWire b = some uart ∧ sentinel b ∧ ∀ i, ticks b i = 3 := by
  unfold check at h
  split at h
  · rename_i budget
    obtain ⟨probe,ok⟩ := service_iff.mp h
    exact ⟨ok,probe,fun i => by cases i; exact budget.1; exact budget.2⟩
  · contradiction

/-- Either budget mutation rejects the invocation before running the guest. -/
theorem wrong_ticks {b i} (bad : ticks b i ≠ 3) : check b = none := by
  cases e : check b with
  | none => rfl
  | some _ => exact False.elim (bad ((accepted e).2.2 i))

/-- Construct the dispatch history using the admitted bytes, not an externally
supplied assertion that both jobs eventually retire. `enough` is dispatch fuel
and `yields` limits voluntary continuations, not a fairness or PIT assumption. -/
theorem progress {b uart} (h : check b = some uart) (r : Runs b)
    (keep : Nat → Bool) (fuel : Nat) (enough : 8 ≤ fuel) :
    let initial := BootImageEntry.prepare b
    ∃ run : History (count initial keep fuel), run.keep = keep ∧
      ∀ irq : BootIRQBudget.Trace run, (∀ i, irq.remaining 0 i = ticks b i) →
      run.yields irq.timer (count initial keep fuel) ≤ 2 →
      run.Finished ∧ count initial keep fuel ≤ 8 ∧
      r.k + r.n + 22566 + History.total run.retired (count initial keep fuel) ≤ 47172 := by
  intro initial
  obtain ⟨ok,probe,t⟩ := accepted h
  have cert := (gate (admission_iff.mp ok).1).1
  obtain ⟨init,ready,_⟩ := BootImageEntry.admitted cert
  refine ⟨drive initial keep fuel init ready,rfl,?_⟩
  intro irq bound y
  exact ServiceBounds.dispatch_budget ok probe r initial keep fuel init ready irq
    (fun i => (bound i).trans (t i)) enough y

/-- No taking the response from the oracle alone: only a matching terminal
wire plus the debug exit can be released. -/
theorem proof {b uart} (h : check b = some uart) :
    Evidence b ∧ uart.length = 119 ∧ released b 33 uart = some (answer b .a,some 255) ∧
    (∀ s bytes, released b s bytes ≠ none → s = 33 ∧ bytes = uart) ∧
    (∀ r : Runs b, r.k + r.n + 22566 ≤ 47101) ∧
    (∀ scratch first xs ys,
      Nonempty (BootQuotaChain.Chain scratch (BootPair.initialWord b) first xs ys) ∧
      ∀ c : BootQuotaChain.Chain scratch (BootPair.initialWord b) first xs ys, ∀ i,
        BootQuotaChain.NoReplay c.terminal i) := by
  obtain ⟨ok,probe,_⟩ := accepted h
  obtain ⟨e,_,len,reply,unique⟩ := completion ok probe
  refine ⟨e,len,reply,unique,ServiceBounds.paired_budget ok probe,?_⟩
  intro scratch first xs ys
  obtain ⟨existsChain,safe⟩ := ServiceBounds.conservation ok scratch first xs ys
  exact ⟨existsChain, fun c i => (safe c i).2⟩

/-- Equal guest A input and code suffice. Guest B may run differently, but
is never the source of guest A's reply. This is deliberately not termination-
sensitive or timing noninterference. -/
theorem observer {b b' uart uart' s s' seen seen' a a' d d'}
    (h : check b = some uart) (h' : check b' = some uart')
    (arg : (job b .a).input = (job b' .a).input)
    (code : (job b .a).code = (job b' .a).code)
    (left : released b s seen = some (a,d)) (right : released b' s' seen' = some (a',d')) :
    a = a' :=
  isolated (admission_iff.mp (accepted h).1).1 (admission_iff.mp (accepted h').1).1 arg code left right

end FormLang.Architecture.ServiceCapstone
