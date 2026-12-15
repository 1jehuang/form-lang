import FormLang.Architecture.ServicePilotGuestDecode
import FormLang.Architecture.ServicePilotLoadedRun

/-! The pilot's last PT_LOAD supplies the bytes for both guest decoders.
Use a read-only projection of loaded physical RAM, separate from the evolving
word memory of `XSt`. The RX identity walks are on the checked image. This
does not model live instruction translation, iTLB state or hardware fetch. -/
namespace FormLang.Architecture.ServicePilotLoadedText
open Backend.X64 Sys.KService Sys.KBootPages
open BootByteWalk (Bytes)
open ServicePilotLoadedRun (load layout installed pilot_segments)
open ServicePilotWitnessElf (pilot pilot_pages pilot_size)
open ServicePilotInvokeBytes (pilot_check)
open ServicePilotCallWarm (prime)
open ServicePilotCallWarm renaming post → afterCall

def fileOff (p : Nat) := 0x19000 + (p - 0x200000)

private theorem present {b : ByteArray} {i : Nat} (bound : i < b.size) :
    b[i]? = some (b[i]?.getD 0) := by
  rw [getElem?_pos b i bound]; rfl

/-- The byte is present in the file, not the loader's out-of-bounds default. -/
theorem byte (ram : Bytes) (p : Nat) (lo : 0x200000 ≤ p) (hi : p < 0x2001a2) :
    pilot[fileOff p]? = some (load pilot ram p) := by
  have h : load pilot ram p = pilot[fileOff p]?.getD 0 := by
    simp only [load, pilot_segments, layout, List.foldl_cons, List.foldl_nil, installed]
    rw [ite_eq_left (by omega), ite_eq_left (by omega)]
    rfl
  have bound : fileOff p < pilot.size := by rw [pilot_size]; unfold fileOff; omega
  exact (present bound).trans (congrArg some h.symm)

/-- Exact user permissions and physical address for every text byte, including
the gap between the two decoder windows, under either job CR3. -/
theorem rx (t : Tenant) (k : Access) {p : Nat} (lo : 0x200000 ≤ p) (hi : p < 0x2001a2)
    (a : Nat) : Walk pilot (jobCR3 pilot t / 4096) k p a ↔ k ≠ .write ∧ a = p :=
  Guest.RetAccess.text_walk pilot_pages t k lo (by omega) a

/-- Half-open physical byte window. -/
def window (m : Bytes) (p stop : Nat) := List.ofFn fun j : Fin (stop-p) => m (p+j.val)

theorem window_eq (ram : Bytes) (p stop : Nat) (lo : 0x200000 ≤ p) (ord : p ≤ stop)
    (hi : stop ≤ 0x2001a2) :
    window (load pilot ram) p stop = (pilot.extract (fileOff p) (fileOff stop)).data.toList := by
  apply List.ext_getElem
  · simp only [window, List.length_ofFn, Array.length_toList]
    change stop - p = (pilot.extract (fileOff p) (fileOff stop)).size
    rw [ByteArray.size_extract, pilot_size]; unfold fileOff; omega
  · intro j hj h
    simp only [window, List.length_ofFn] at hj
    simp only [window, List.getElem_ofFn, Array.getElem_toList]
    have bound : j < (pilot.extract (fileOff p) (fileOff stop)).size := h
    have val := byte ram (p+j) (by omega) (by omega)
    rw [show fileOff (p+j) = fileOff p + j by unfold fileOff; omega,
      getElem?_pos pilot _ (ByteArray.getElem_extract_aux bound)] at val
    exact (Option.some.inj val).symm.trans (ByteArray.getElem_extract bound).symm

def ingress (m : Bytes) := window m 0x200000 0x200009

theorem ingress_eq (ram : Bytes) :
    ingress (load pilot ram) = (pilot.extract 0x19000 0x19009).data.toList := by
  have h := window_eq ram 0x200000 0x200009 (by decide) (by decide) (by decide)
  rw [show fileOff 0x200000 = 0x19000 by rfl, show fileOff 0x200009 = 0x19009 by rfl] at h
  exact h

theorem fetch_eq (ram : Bytes) (pc : Nat) :
    Guest.Shim.fetch (ingress (load pilot ram)) pc =
      Guest.Shim.fetch (pilot.extract 0x19000 0x19009).data.toList pc := by
  rw [ingress_eq]

theorem invoke_eq (ram : Bytes) : window (load pilot ram) 0x200030 0x2001a2 =
    (pilot.extract 0x19030 0x191a2).data.toList := by
  have h := window_eq ram 0x200030 0x2001a2 (by decide) (by decide) (by decide)
  rw [show fileOff 0x200030 = 0x19030 by rfl, show fileOff 0x2001a2 = 0x191a2 by rfl] at h
  exact h

/-- Start at the physical PC and stop at the PT_LOAD limit. -/
def decodeAt (m : Bytes) (pc : Nat) := dec ((window m pc 0x2001a2).map UInt8.toNat)

private theorem suffix (m : Bytes) (p pc stop : Nat) (lo : p ≤ pc) :
    (window m p stop).drop (pc-p) = window m pc stop := by
  apply List.ext_getElem
  · simp only [window, List.length_drop, List.length_ofFn]; omega
  · intro j _ _
    simp only [window, List.getElem_drop, List.getElem_ofFn]
    exact congrArg m (by omega)

/-- No instruction-boundary assumption. This also covers misaligned PCs and
empty suffixes at or beyond the end. -/
theorem decode_eq (ram : Bytes) {pc : Nat} (lo : 0x200030 ≤ pc) :
    decodeAt (load pilot ram) pc = ServicePilotInvokeBytes.decodeAt pilot pc := by
  rw [decodeAt, ← suffix _ _ _ _ lo, invoke_eq, List.map_drop, ServicePilotInvokeBytes.decodeAt]

/-- The instruction, its length, the successor PC and the next state are
determined by RAM and the current state. No file input or lifted PC. -/
inductive Trace (m : Bytes) : Nat → XSt → Nat → XSt → Nat → Prop where
  | done {p x} : Trace m p x p x 0
  | step {p x i k} {q : Nat} {r z n} : 0x200030 ≤ p → 0 < k → p + k ≤ 0x2001a2 →
      decodeAt m p = some (i,k) → Guest.Fetch.byteNext ((p : Int) + k) x i = some (q : Int) →
      Trace m q (exec1 i x) r z n → Trace m p x r z (n+1)

/-- Both directions, including partial traces and taken back edges. -/
theorem trace_iff (ram : Bytes) {p x pc y n} :
    Trace (load pilot ram) p x pc y n ↔ ServicePilotInvokeBytes.Trace pilot p x pc y n := by
  constructor
  · intro path
    induction path with
    | done => exact .done
    | step lo pos hi d a _ ih => exact .step lo pos hi ((decode_eq ram lo).symm.trans d) a ih
  · intro path
    induction path with
    | done => exact .done
    | step lo pos hi d a _ ih => exact .step lo pos hi ((decode_eq ram lo).trans d) a ih

theorem sites (ram : Bytes) : ServicePilotGuestDecode.Sites (ingress (load pilot ram)) := by
  rw [ingress_eq]; exact ServicePilotGuestDecode.sites pilot_check

/-- The CALL, Invoke steps and RET, then INT 129 at the translated return
address. `sites` includes the UD2 continuation, not a retirement of UD2. -/
structure Run (m : Bytes) (x z : XSt) (n : Nat) : Prop where
  sites : ServicePilotGuestDecode.Sites (ingress m)
  call : Guest.Shim.Run (ingress m) 0x200000 (prime x) 0x200030 (afterCall x) 1
  bytes : Trace m 0x200030 (afterCall x) 0x2001a1 z n
  ret : decodeAt m 0x2001a1 = some (.ret,1)
  target : Guest.RetAccess.destination z = some 0x200005
  int : ServicePilotGuestDecode.decodeInt (ingress m) (Guest.RetAccess.destination z) =
    some (129,0x200007)

variable {q : Request} {x z : XSt} {n : Nat}

theorem loaded (ram : Bytes) (r : ServicePilotGuestDecode.Run pilot q x z n) :
    Run (load pilot ram) x z n := by
  refine ⟨sites ram, ?_, (trace_iff ram).2 r.bytes, (decode_eq ram (by decide)).trans r.ret,
    r.target, ?_⟩
  · rw [ingress_eq]; exact r.call
  · rw [ingress_eq]; exact r.int

/-- Every RAM-decoded prefix from this CALL has a complete next instruction
inside the segment. At the full count that instruction is the one-byte RET. -/
theorem every_prefix (ram : Bytes) (r : ServicePilotGuestDecode.Run pilot q x z n) {pc y m}
    (seg : Trace (load pilot ram) 0x200030 (afterCall x) pc y m) :
    m ≤ n ∧ ∃ i k, decodeAt (load pilot ram) pc = some (i,k) ∧
      0x200030 ≤ pc ∧ 0 < k ∧ pc+k ≤ 0x2001a2 ∧
      (m = n → pc = 0x2001a1 ∧ y = z ∧ i = .ret ∧ k = 1) := by
  obtain ⟨_, le, _, j, path, pos, more⟩ :=
    ServicePilotGuestDecode.every_prefix pilot_check r ((trace_iff ram).1 seg)
  obtain ⟨_, i, k, d, lo, size, hi⟩ := ServicePilotInvokeBytes.every_prefix pilot_check path
  subst pc
  refine ⟨le, i, k, (decode_eq ram lo).trans d, lo, size, hi, ?_⟩
  intro full
  rw [full, Nat.sub_self] at more
  cases more
  have last := (ServicePilotInvokeBytes.terminal pilot_check).1
  rw [last, r.ret] at d
  cases d
  exact ⟨last, rfl, rfl, rfl⟩

#print axioms byte
#print axioms rx
#print axioms fetch_eq
#print axioms decode_eq
#print axioms trace_iff
#print axioms loaded
#print axioms every_prefix

end FormLang.Architecture.ServicePilotLoadedText
