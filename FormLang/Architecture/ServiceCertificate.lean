import FormLang.Architecture.BootFaultPolicy
import FormLang.Backend.X64ServiceWire
import FormLang.Backend.X64EraseWitness
import FormLang.Architecture.BootPauseChain
import FormLang.Sys.KBitsetOptimal

/-!
# Static paired-service contract

`accept` is for *staged service requests*, not the unpatched template or
standalone short-gas diagnostic. It bounds the lengths before reading words.
We reconstruct both payloads from the same bytes used to check paging, code,
and the reporting slice. There is no supplied guest result or cost oracle.

This is a composition at explicit interfaces. The warm guest runs and reset
witnesses are not one continuous machine history. A/D updates, invariant
restoration, and issuing both resets after the correct terminal events remain
supervisor obligations. UART order is A then B. Observations exclude timing.
-/
namespace FormLang.Architecture.ServiceCertificate
open Backend.X64 Sys KBootPages KService KInvoke PairedService Guest

abbrev Image := ByteArray

def word (b : Image) (t : Tenant) := entry b (root t + 4)

def validInput (b : Image) (t : Tenant) : Bool :=
  let w := word b t
  decide (w 0 < 256 ∧ w 1 ≤ 256 ∧ w 2 = w 1) &&
    (List.range (w 1)).all fun j => decide (w (3+j) < 256)

def accept (b : Image) : Bool :=
  PairedImage.accept b && Receipt.accept b &&
  ([Tenant.a, .b].all fun t => Placement.layout b t && validInput b t)

/-- Only the payload is reconstructed here. Authentication and the epoch
are supplied separately by the caller, not inferred from a tenant's bytes. -/
def job (b : Image) (t : Tenant) : Request :=
  let w := word b t
  { owner := slot t, epoch := 0, input := UInt8.ofNat (w 0),
    code := (List.range (w 1)).map fun j => UInt8.ofNat (w (3+j)) }

theorem inputs {b} (h : accept b) (t : Tenant) : Input b t (job b t) := by
  simp only [accept,Bool.and_eq_true,List.all_eq_true] at h
  obtain ⟨lay,ok⟩ := h.2 t (by cases t <;> simp)
  simp only [validInput,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range] at ok
  obtain ⟨⟨arg,len,gas⟩,payload⟩ := ok
  refine ⟨h.1.1,lay,?_,?_,?_,?_,?_⟩
  · simpa [job] using len
  · exact (UInt8.toNat_ofNat'.trans (Nat.mod_eq_of_lt arg)).symm
  · simp [job,word]
  · simpa [job,word] using gas
  · intro j hj
    simp only [job,List.length_map,List.length_range] at hj
    have idx : j < (List.range (word b t 1)).length := by simpa
    simp only [job,loadCode,List.getElem?_map,List.getElem?_eq_getElem idx,
      List.getElem_range,Option.map_some,Option.getD_some,UInt8.toNat_ofNat']
    exact (Nat.mod_eq_of_lt (payload j hj)).symm

theorem gate {b} (ok : accept b) : PairedImage.accept b ∧ Receipt.accept b :=
  Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1

/-- The host releases a result only on the specified exit and exact wire. -/
def released (b : Image) (status : Nat) (uart : Receipt.Bytes) :=
  if status = 33 ∧ ServiceWire.oracle b = some uart then Receipt.readPair uart else none

theorem expected_wire {b} (h : accept b) :
    let run := fun t => engine (job b t).input (job b t).code
    ServiceWire.oracle b = some (Receipt.transcript (run .a) (run .b)) := by
  intro run
  have pred (t : Tenant) : (predict b t).bind ServiceWire.value = some (run t) := by
    rw [prediction (inputs h t)]
    unfold run
    cases engine (job b t).input (job b t).code <;> rfl
  exact (ServiceWire.wire (gate h).2 (pred .a) (pred .b)).1

private theorem decode_iff {u v : Option UInt8} {status : Nat} {uart : Receipt.Bytes}
    {a d : Option UInt8} :
    (if status = 33 ∧ some (Receipt.transcript u v) = some uart then Receipt.readPair uart else none) = some (a,d) ↔
    status = 33 ∧ uart = Receipt.transcript a d ∧ a = u ∧ d = v := by
  constructor
  · intro r
    split at r
    · rename_i ok
      have out := (Option.some.inj ok.2).symm
      rw [out, Receipt.paired] at r
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj r)
      exact ⟨ok.1,out,rfl,rfl⟩
    · contradiction
  · rintro ⟨rfl,rfl,rfl,rfl⟩
    rw [ite_eq_left (by exact ⟨rfl,rfl⟩),Receipt.paired]

/-- Exact recognition, including rejection of any missing, additional or
altered byte. This is independent of whether a machine ever finishes. -/
theorem release_iff {b status uart a d} (h : accept b) :
    released b status uart = some (a,d) ↔
    status = 33 ∧ uart = Receipt.transcript a d ∧
    a = engine (job b .a).input (job b .a).code ∧
    d = engine (job b .b).input (job b .b).code := by
  unfold released
  rw [expected_wire h]
  exact decode_iff

/-- Only A's input and code are public to A. Neither the second input nor
any surrounding bytes need agree. Both completions must have been accepted. -/
theorem isolated {b b' s s' u u' a a' d d'} (h : accept b) (h' : accept b')
    (arg : (job b .a).input = (job b' .a).input)
    (code : (job b .a).code = (job b' .a).code)
    (left : released b s u = some (a,d)) (right : released b' s' u' = some (a',d')) : a = a' := by
  rw [((release_iff h).mp left).2.2.1, ((release_iff h').mp right).2.2.1, arg, code]

/-- A completed machine segment. Job A uses linked timer transitions. B
uses the weaker live-state contract. No input specifies a returned value. -/
structure Runs (b : Image) where
  x : XSt
  y : XSt
  u : XSt
  v : XSt
  k : Nat
  n : Nat
  pauses : Nat
  first : Low.Entry b .a (job b .a) x
  second : Low.Entry b .b (job b .b) u
  chain : BootPauseChain.Chain b (job b .a).code.length 0 x Low.stop y k pauses
  trace : Resume.Trace .b (job b .b).code.length 0 u Low.stop v n

private theorem asTrace {x y : XSt} {p q : Int} {k} (t : Tenant) (n : Nat)
    (r : XSteps guestProgram p x q y k) : Resume.Trace t n p x q y k := by
  induction r with
  | refl => exact .refl
  | step f g _ ih => exact .step f g ih

/-- Warm-entry nonvacuity: either job may have arbitrary unobserved RAM.
The burst is an instruction-boundary witness, not a claim that the real PIT
can interrupt more times than its supervisor allowance. -/
theorem exists_runs {b} (h : accept b) (ramA ramB : Nat → Nat) (pauses : Nat) :
    ∃ r : Runs b, r.pauses = pauses ∧ r.x = Low.input b .a ramA ∧ r.u = Low.input b .b ramB := by
  have left := inputs h .a
  have right := inputs h .b
  obtain ⟨y,k,r,_⟩ := BootPauseChain.completed_burst left ramA pauses
  obtain ⟨_,_,v,n,g,_⟩ := Low.paired right ramB
  exact ⟨⟨_,_,_,_,k,n,pauses,Low.ready left ramA,Low.ready right ramB,r,asTrace _ _ g⟩,rfl,rfl,rfl⟩

def answer (b : Image) (t : Tenant) := engine (job b t).input (job b t).code

/-- No completion assumed for either arbitrary timer prefix. The separate
reference `Low.Post` counts only user instructions, not timer time. -/
theorem price {b} (h : accept b) (r : Runs b) :
    r.k + r.n ≤ 95 * ((job b .a).code.length + (job b .b).code.length) + 120 ∧
    r.k + r.n ≤ 48760 := by
  have a := inputs h .a
  have d := inputs h .b
  have u := (BootPauseChain.every_return a r.first r.chain).1
  have v := (Resume.every_return d r.second r.trace).2.2.2
  have := a.len
  have := d.len
  omega

theorem receipt {b} (h : accept b) (r : Runs b) :
    ServiceWire.value (Low.reply r.y) = some (answer b .a) ∧
    ServiceWire.value (Low.reply r.v) = some (answer b .b) ∧
    released b 33 (Receipt.transcript (answer b .a) (answer b .b)) = some (answer b .a, answer b .b) := by
  have a := inputs h .a
  have d := inputs h .b
  obtain ⟨v,w,left,right,actual,_⟩ := ServiceWire.resumed (gate h).2 a d r.first r.second
    (r.chain.refines a.image) r.trace
  have out : released b 33 (Receipt.transcript v w) = some (v,w) := by
    rw [released,ite_eq_left (show 33 = 33 ∧ _ from ⟨rfl,actual⟩)]
    exact Receipt.paired v w
  have e := ((release_iff h).mp out).2.2
  exact ⟨left.trans (congrArg some e.1), right.trans (congrArg some e.2),
    (release_iff h).mpr ⟨rfl,rfl,rfl,rfl⟩⟩

/-- Exact wire conditions in terms of the sampled events. No ordering or
number of successful exits assumed. A fault may be indistinguishable from
an invalid opcode, but cannot forge an expected successful byte. -/
theorem reports_iff {b} (h : accept b) (fs : List Receipt.Frame) :
    (Receipt.program b).map (fun p => BootFaultPolicy.run p fs) =
      some (Receipt.transcript (answer b .a) (answer b .b), .halt 16) ↔
    (∀ f ∈ fs, ¬BootFaultPolicy.malformed f) ∧
    BootFaultPolicy.reports fs = BootFaultPolicy.ordered (answer b .a) (answer b .b) :=
  BootFaultPolicy.checked_transcript_iff (gate h).2 fs _ _

/-- Model projection for deployment review. Two bodies, two warm reset calls
and no other work. Neither total service latency nor whole-machine cost. -/
def Erases (b : Image) (t : Tenant) (dirty : Nat → Nat) (total : Nat) : Prop :=
  let x := Scrub.Low.resetCaller b t (Scrub.Low.resetMemory dirty)
  ∃ y w n m,
    let v := Scrub.Low.resetCaller b (peer t) y.m.mem
    XSteps Scrub.reset 0 x 28 y n ∧ XSteps Scrub.reset 0 v 28 w m ∧
    n + m = total ∧ (∀ i, privateByte (peer t) i → Scrub.Low.byte y i = Isa.getB (dirty (cell i)) (i%8) 1) ∧
    ∀ j i, privateByte j i → Scrub.Low.byte w i = 0

theorem erase {b} (h : accept b) (t : Tenant) (dirty : Nat → Nat) : Erases b t dirty 22566 := by
  obtain ⟨y,w,n,m,_,first,_,last,_,_,count,_,frame,clear⟩ :=
    Scrub.Low.erase_witness (gate h).1 (inputs h t).job (inputs h (peer t)).job dirty
  exact ⟨y,w,n,m,first,last,count,frame,clear⟩

/-- The closed statements below share a single checked image. Separate
segment witnesses are deliberate: this is not a continuous boot theorem. -/
structure Evidence (b : Image) : Prop where
  access : ∀ t k va pa, Walk b (jobCR3 b t / 4096) k va pa → ¬privateByte (peer t) pa
  linked : b.extract 0x19050 (0x19050+370) = ⟨Invoke.expected.toArray⟩ ∧
    b.extract 0x1cb0 (0x1cb0+100) = ⟨Scrub.resetBytes.toArray⟩
  lifecycle : ∀ scratch first, KBootQuota.Lifecycle scratch (BootPair.initialWord b)
    (fun i => (job b (KBootQuota.job i)).code.length) first
  runnable : Nonempty (Runs b)
  results : ∀ r : Runs b, ServiceWire.value (Low.reply r.y) = some (answer b .a) ∧
    ServiceWire.value (Low.reply r.v) = some (answer b .b) ∧
    released b 33 (Receipt.transcript (answer b .a) (answer b .b)) = some (answer b .a,answer b .b)
  reset : ∀ t dirty, Erases b t dirty 22566
  budget : ∀ r : Runs b, r.k + r.n + 22566 ≤ 71326

theorem certificate {b} (h : accept b) : Evidence b := by
  obtain ⟨r,_⟩ := exists_runs h (fun _ => 0) (fun _ => 0) 0
  refine ⟨PairedImage.confinement (gate h).1, PairedService.linked (gate h).1, ?_,
    ⟨r⟩,receipt h,erase h,fun run => Nat.add_le_add_right (price h run).2 _⟩
  intro scratch first
  exact KBootQuota.ingress (q := fun i => job b (KBootQuota.job i)) (fun _ => inputs h _)
    scratch _ (fun _ => rfl) first

end FormLang.Architecture.ServiceCertificate
