import FormLang.Architecture.ServiceCertificate
import FormLang.Backend.X64GuestShim
import FormLang.Backend.X64QuotaLow

/-!
# Production-shaped request admission, not a production release

The public host lane always stages full gas for both jobs. Short/extra gas
is a separate diagnostic workload. Neither the supervisor template nor a
narrowed byte truncation counts as evidence for an admitted request.
-/
namespace FormLang.Architecture.ServicePolicy
open Backend.X64 Sys KBootPages ServiceCertificate

def fullGas (b : ByteArray) : Bool :=
  [Tenant.a,.b].all fun t => word b t 2 == word b t 1

def checkedWire (b : ByteArray) : Option Receipt.Bytes :=
  if ServiceCertificate.accept b && Guest.Shim.check b then ServiceWire.oracle b else none

theorem full {b} (ok : ServiceCertificate.accept b) : fullGas b := by
  apply List.all_eq_true.mpr
  intro t _
  exact beq_iff_eq.mpr ((inputs ok t).gas.trans (inputs ok t).count.symm)

theorem admission_iff {b uart} : checkedWire b = some uart ↔
    ServiceCertificate.accept b ∧ Guest.Shim.check b ∧
    uart = Receipt.transcript (answer b .a) (answer b .b) := by
  unfold checkedWire
  by_cases ok : ServiceCertificate.accept b
  · rw [expected_wire ok]
    cases e : Guest.Shim.check b <;> simp [ok,answer,eq_comm]
  · simp [ok]

/-- The public adapter has one constant peer; this is a property of the
staged data, not an assumption that the sentinel returned the right answer. -/
def sentinel (b : ByteArray) : Bool :=
  let w := word b .b
  w 0 == 0 && w 1 == 1 && w 2 == 1 && w 3 == 2

theorem peer_reply {b} (h : ServiceCertificate.accept b) (probe : sentinel b) :
    answer b .b = some 255 := by
  have e := PairedService.prediction (inputs h .b)
  change _ = some ((answer b .b).elim _ _) at e
  simp only [sentinel,Bool.and_eq_true,beq_iff_eq,word] at probe
  obtain ⟨⟨⟨a,l⟩,g⟩,op⟩ := probe
  have expected : PairedService.predict b .b = some (.result 255) := by
    simp only [PairedService.predict,a,l,g]
    simp [KGuest.interpret,KGuest.step,op]
  rw [expected] at e
  cases v : answer b .b <;> simp [v] at e ⊢
  exact e.symm

theorem completion {b uart} (ok : checkedWire b = some uart) (probe : sentinel b) :
    Evidence b ∧ fullGas b ∧ uart.length = 119 ∧
    released b 33 uart = some (answer b .a,some 255) ∧
    ∀ status actual, released b status actual ≠ none → status = 33 ∧ actual = uart := by
  have h := (admission_iff.mp ok).1
  have eq := (admission_iff.mp ok).2.2
  refine ⟨certificate h,full h,congrArg List.length eq |>.trans (Receipt.wire_length _ _),?_,?_⟩
  · apply (release_iff h).mpr
    refine ⟨rfl,?_,rfl,(peer_reply h probe).symm⟩
    exact eq.trans (congrArg (Receipt.transcript _) (peer_reply h probe))
  · intro status actual ne
    unfold released at ne
    split at ne
    · rename_i ok'
      exact ⟨ok'.1,(Option.some.inj (ok'.2.symm.trans (expected_wire h))).trans eq.symm⟩
    · exact False.elim (ne rfl)

/-- Lift the checked gas words to the native quota block witnesses for
both retirement orders. Intervening setup/scrub/dispatch are at the Sys
boundary here. The input memory is the image view, not a loaded-state axiom. -/
theorem quotas {b uart} (ok : checkedWire b = some uart) (regs : Nat → Nat) (first : Bool) :
    let m := BootPair.initialWord b
    ∃ n u v, Quota.Low.NativeStart b regs m n ∧
      (∀ i, KBootQuota.Held n i (job b (KBootQuota.job i)).code.length false) ∧
      Quota.Low.NativeEnd b regs n first u ∧ Quota.Low.NativeEnd b regs u (!first) v ∧
      ∀ i, KBootQuota.Held v i (job b (KBootQuota.job i)).code.length true := by
  intro m
  have h := (admission_iff.mp ok).1
  have eq (i) : KBootQuota.gas b i = (job b (KBootQuota.job i)).code.length :=
    (KBootQuota.gas_word b i).trans (inputs h _).gas
  obtain ⟨n,u,v,start,live,one,_,_,two,done⟩ := Quota.Low.paired (gate h).1 regs m
    (fun _ => rfl) first (fun i => by rw [eq]; exact (inputs h _).len)
  exact ⟨n,u,v,start,fun i => eq i ▸ live i,one,two,fun i => eq i ▸ done i⟩

/-- Diagnostic short/extra-gas requests are outside the full-gas profile.
The host ingress uses `serviceWire`, never this diagnostic branch. -/
def serviceWire (b : ByteArray) : Option Receipt.Bytes :=
  if sentinel b then checkedWire b else none

theorem service_iff {b uart} : serviceWire b = some uart ↔
    sentinel b ∧ checkedWire b = some uart := by
  unfold serviceWire; cases e : sentinel b <;> simp

theorem public_reply {b uart} (ok : serviceWire b = some uart) :
    Evidence b ∧ uart.length = 119 ∧ released b 33 uart = some (answer b .a,some 255) ∧
    ∀ status actual, released b status actual ≠ none → status = 33 ∧ actual = uart := by
  obtain ⟨probe,wire⟩ := service_iff.mp ok
  obtain ⟨evidence,_,len,out,unique⟩ := completion wire probe
  exact ⟨evidence,len,out,unique⟩

end FormLang.Architecture.ServicePolicy
