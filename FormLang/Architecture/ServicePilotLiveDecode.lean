import FormLang.Architecture.ServicePilotLoadedText

/-! Read the pilot guest instructions from the current `XSt`, including
between the two translations of the warm entry and at every Invoke prefix.
This is a sequential projection of physical data memory. It makes no claim
about instruction-side translation, caching or fetch coherence. -/
namespace FormLang.Architecture.ServicePilotLiveDecode
open Backend.X64 Sys.KService
open BootByteWalk (Bytes readLE word)
open ServicePilotLoadedRun (load)
open ServicePilotWitnessElf (pilot)
open ServicePilotInvokeBytes (pilot_check)
open ServicePilotCallWarm (prime)
open ServicePilotCallWarm renaming post → afterCall
open ServicePilotGuestDecode (leave decodeInt)
open ServicePilotLoadedText (window ingress decodeAt)

/-- Agreement of the initial guest text words with loaded RAM. The byte
projection only uses the aligned cells, including the last partial one. -/
def Text (m : Bytes) (x : XSt) : Prop :=
  ∀ a, 0x200000 ≤ a → a < 0x2001a2 → x.m.mem a = word m a

def bytes (x : XSt) : Bytes := fun a => UInt8.ofNat (Scrub.Low.byte x a)

private theorem digit (m : Bytes) (p n j : Nat) (h : j < n) :
    Isa.getB (readLE m p n) j 1 = (m (p+j)).toNat := by
  unfold Isa.getB
  induction j generalizing p n with
  | zero =>
    cases n with
    | zero => contradiction
    | succ n =>
      rw [readLE, Nat.pow_zero, Nat.div_one, Nat.pow_one, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (m p).toNat_lt, Nat.add_zero]
  | succ j ih =>
    cases n with
    | zero => contradiction
    | succ n =>
      rw [readLE, Nat.pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by decide),
        Nat.div_eq_of_lt (m p).toNat_lt, Nat.zero_add, ih _ _ (by omega),
        show p + 1 + j = p + j.succ by omega]

variable {m : Bytes} {x y z : XSt}

theorem Text.byte (text : Text m x) {a : Nat} (lo : 0x200000 ≤ a) (hi : a < 0x2001a2) :
    bytes x a = m a := by
  unfold bytes Scrub.Low.byte
  rw [text (cell a) (by unfold cell; omega) (by unfold cell; omega), word,
    digit m _ _ _ (Nat.mod_lt _ (by decide)), show cell a + a % 8 = a by unfold cell; omega,
    UInt8.ofNat_toNat]

theorem Text.window_eq (text : Text m x) {p stop : Nat} (lo : 0x200000 ≤ p)
    (hi : stop ≤ 0x2001a2) : window (bytes x) p stop = window m p stop := by
  unfold window
  apply congrArg List.ofFn
  funext j
  exact text.byte (by omega) (by omega)

theorem Text.ingress_eq (text : Text m x) : ingress (bytes x) = ingress m :=
  text.window_eq (by decide) (by decide)

theorem Text.decode_eq (text : Text m x) {pc : Nat} (lo : 0x200030 ≤ pc) :
    decodeAt (bytes x) pc = decodeAt m pc := by
  unfold decodeAt
  rw [text.window_eq (by omega) (Nat.le_refl _)]

/-! A/D writes can only increase the affected words. Explicit guest stores
are private, so the same order holds throughout the text. Equal endpoints
then force *every* intermediate word to be unchanged. -/
open X86

private theorem miss_le (s : MSt) (va : Nat) (wr : Bool) (a : Nat) :
    s.mem a ≤ (xmiss s va wr).2.2.2 a := by
  have h : s.mem a ≤ (walkFrom s va).2.2 a := by
    unfold walkFrom
    rcases ServicePilotAdKeep.walkL_cases va a _ _ _ _ _ s.mem with e | e <;> rw [e]
    · exact Nat.le_refl _
    · unfold setA; split <;> omega
  unfold xmiss
  generalize walkFrom s va = r at h ⊢
  rcases r with ⟨_ | L, c, mem⟩
  · exact h
  · dsimp only at h ⊢
    split
    · cases wr
      · exact h
      · simp only [ite_true, X86.upd]
        split
        · next eq => subst a; unfold setD; split <;> omega
        · exact h
    · exact h

private theorem translation_le (s : MSt) (va : Nat) (wr : Bool) (a : Nat) :
    s.mem a ≤ (xlate s va wr).2.2.2 a := by
  unfold xlate
  split
  · exact Nat.le_refl _
  · split
    · exact Nat.le_refl _
    · exact miss_le s va wr a

private theorem store_le (s : MSt) (ra rs a : Nat)
    (off : ∀ p, (xlate s (s.reg ra) true).1 = some p → a ≠ p) :
    s.mem a ≤ (X86.step (.st ra rs) s).1.mem a := by
  have h := translation_le s (s.reg ra) true a
  simp only [X86.step]
  generalize xlate s (s.reg ra) true = r at off h ⊢
  rcases r with ⟨_ | p, tlb, c, mem⟩
  · exact h
  · simp only [X86.upd, ite_eq_right (off p rfl)]; exact h

private theorem below {b : ByteArray} {s : MSt} (ready : BootCacheWalk.Ready b .a s)
    {va p : Nat} (hit : (xlate s va true).1 = some p) : p < 0x200000 := by
  by_cases high : KBASE ≤ va
  · simp [xlate, high, ready.user] at hit
  have own := BootCacheData.write_private ready (Nat.lt_of_not_ge high) hit
  simp only [Sys.KBootPages.privateByte, Sys.KBootPages.root] at own
  omega

private theorem read_le (s : MSt) (rd ra a : Nat) :
    s.mem a ≤ (X86.step (.ld rd ra) s).1.mem a := by
  have h := translation_le s (s.reg ra) false a
  simp only [X86.step]
  generalize xlate s (s.reg ra) false = r at h ⊢
  rcases r with ⟨_ | p, tlb, c, mem⟩ <;> exact h

private theorem step_le {b : ByteArray} (ready : BootCacheWalk.Ready b .a x.m)
    (i : XInstr) {a : Nat} (lo : 0x200000 ≤ a) : x.m.mem a ≤ (exec1 i x).m.mem a := by
  have bound (va p : Nat) (hit : (xlate x.m va true).1 = some p) : a ≠ p :=
    Nat.ne_of_gt (Nat.lt_of_lt_of_le (below ready hit) lo)
  cases i <;> try exact Nat.le_refl _
  case cmovb => simp only [exec1]; split <;> exact Nat.le_refl _
  case ld rd ra => exact read_le x.m rd ra a
  case pop r => exact read_le x.m r RSP a
  case st ra rs => exact store_le x.m ra rs a (bound _)
  case push r =>
    let u := x.set RSP (x.r RSP - 8)
    exact store_le u.m RSP r a (bound (u.r RSP))
  case ldz k rd ra =>
    have h := translation_le x.m (x.r ra) false a
    simp only [exec1, subLd]
    generalize xlate x.m (x.r ra) false = r at h ⊢
    rcases r with ⟨_ | p, tlb, c, mem⟩ <;> exact h
  case stn k ra rs =>
    have h := translation_le x.m (x.r ra) true a
    have off : ∀ p, (xlate x.m (x.r ra) true).1 = some p → a ≠ cell p := by
      intro p hp
      have := below ready hp
      unfold cell; omega
    simp only [exec1, subSt]
    generalize xlate x.m (x.r ra) true = r at h off ⊢
    rcases r with ⟨_ | p, tlb, c, mem⟩
    · exact h
    · simp only [X86.upd, ite_eq_right (off p rfl)]; exact h

variable {b : ByteArray} {q : Request} {n : Nat}

private theorem push_le (warm : ServicePilotCallWarm.Warm b x) {a : Nat} (lo : 0x200000 ≤ a) :
    (prime x).m.mem a ≤ (afterCall x).m.mem a := by
  let u := (prime x).set 0 0x200005
  let v := u.set RSP (u.r RSP - 8)
  have sp : (afterCall x).r RSP = v.m.reg RSP := by
    change X86.upd (prime x).m.reg RSP ((X86.step (.st RSP 0) v.m).1.reg RSP) RSP = _
    simp only [X86.upd, ite_true, X86.step]
    split <;> rfl
  have addr := sp.symm.trans warm.rsp
  apply store_le v.m RSP 0 a
  intro p hit
  change (xlate (prime x).m (v.m.reg RSP) true).1 = some p at hit
  rw [addr, warm.write] at hit
  cases hit
  omega

theorem Text.after_call (text : Text m x) (warm : ServicePilotCallWarm.Warm b x) :
    Text m (afterCall x) := by
  intro a lo hi
  have off : ¬ ServicePilotDenied.TableByte .a a := by
    simp only [ServicePilotDenied.TableByte, Sys.KBootPages.root]; omega
  exact (warm.mem a off (by omega)).trans (text a lo hi)

private theorem between {u v w d : Nat} (left : u = d) (right : w = d)
    (lower : u ≤ v) (upper : v ≤ w) : v = d := by
  rw [left] at lower
  rw [right] at upper
  exact Nat.le_antisymm upper lower

/-- The read fill already happened by the time the shim decodes CALL.
`Warm` suffices, without assuming `Ready` or empty caches again at `x`. -/
theorem Text.at_call (text : Text m x) (warm : ServicePilotCallWarm.Warm b x) :
    Text m (prime x) := by
  intro a lo hi
  exact between (text a lo hi) (text.after_call warm a lo hi)
    (miss_le x.m 0x201000 false a) (push_le warm lo)

theorem Text.at_ret (text : Text m x) (r : ServicePilotGuestDecode.Run b q x z n) :
    Text m z := by
  intro a lo hi
  exact (r.preserved a (by omega)).trans (text a lo hi)

theorem Text.at_int (text : Text m x) (r : ServicePilotGuestDecode.Run b q x z n) :
    Text m (leave z) := text.at_ret (z := z) r

private theorem segment_le {p j k l} (warm : ServicePilotCallWarm.Warm b x)
    (pre : XSteps Invoke.program 0 (afterCall x) p y k)
    (seg : XSteps Invoke.program p y j z l) {a : Nat} (lo : 0x200000 ≤ a) :
    y.m.mem a ≤ z.m.mem a := by
  induction seg generalizing k with
  | refl => exact Nat.le_refl _
  | step f advance _ ih =>
    have ready := ServicePilotInvokeReady.ready_prefix warm.ready (by rw [warm.rsp]; decide) pre
    exact Nat.le_trans (step_le ready _ lo) (ih (pre.trans (.one f advance)))

variable {ram : Bytes}

/-- The exact CALL, INT and UD2 encodings on a live projection. This does
not assert a retirement of the UD2 continuation. -/
theorem Text.sites (text : Text (load pilot ram) x) :
    ServicePilotGuestDecode.Sites (ingress (bytes x)) := by
  rw [text.ingress_eq]
  exact ServicePilotLoadedText.sites ram

/-- Any prefix from the loaded decoder, even one ending just after a
backwards jump, has all the same text words in its actual current state. -/
theorem prefix_text (r : ServicePilotGuestDecode.Run pilot q x z n)
    (text : Text (load pilot ram) x) {pc k}
    (seg : ServicePilotLoadedText.Trace (load pilot ram) 0x200030 (afterCall x) pc y k) :
    Text (load pilot ram) y := by
  obtain ⟨_, _, _, _, path, _, more⟩ :=
    ServicePilotGuestDecode.every_prefix pilot_check r ((ServicePilotLoadedText.trace_iff ram).1 seg)
  intro a lo hi
  exact between (text.after_call r.warm a lo hi) (text.at_ret r a lo hi)
    (segment_le r.warm .refl path lo) (segment_le r.warm path more lo)

/-- There is no external instruction stream. Each step decodes bytes from
its own input state, then uses that instruction for both `byteNext` and `exec1`. -/
inductive Trace : Nat → XSt → Nat → XSt → Nat → Prop where
  | done {p x} : Trace p x p x 0
  | step {p x i k} {q : Nat} {r z n} : 0x200030 ≤ p → 0 < k → p + k ≤ 0x2001a2 →
      decodeAt (bytes x) p = some (i,k) → Guest.Fetch.byteNext ((p : Int) + k) x i = some (q : Int) →
      Trace q (exec1 i x) r z n → Trace p x r z (n+1)

private theorem extend {p pc j k} (pre : ServicePilotLoadedText.Trace m p x pc y k)
    (one : ServicePilotLoadedText.Trace m pc y j z 1) :
    ServicePilotLoadedText.Trace m p x j z (k+1) := by
  induction pre with
  | done => exact one
  | step lo pos hi d a _ ih => exact .step lo pos hi d a (ih one)

private theorem continue_iff (r : ServicePilotGuestDecode.Run pilot q x z n)
    (text : Text (load pilot ram) x) {p u pc k l}
    (pre : ServicePilotLoadedText.Trace (load pilot ram) 0x200030 (afterCall x) p u k) :
    Trace p u pc y l ↔ ServicePilotLoadedText.Trace (load pilot ram) p u pc y l := by
  induction l generalizing p u k with
  | zero => constructor <;> intro seg <;> cases seg <;> exact .done
  | succ l ih =>
    have here := prefix_text r text pre
    constructor
    · intro seg
      cases seg with
      | step lo pos hi d a tail =>
        have loaded := (here.decode_eq lo).symm.trans d
        exact .step lo pos hi loaded a ((ih (extend pre (.step lo pos hi loaded a .done))).1 tail)
    · intro seg
      cases seg with
      | step lo pos hi d a tail =>
        exact .step lo pos hi ((here.decode_eq lo).trans d) a
          ((ih (extend pre (.step lo pos hi d a .done))).2 tail)

/-- Equality of the reachable traces in both directions, with no assumption
that a live prefix is a prefix of the supplied completed run. -/
theorem trace_iff (r : ServicePilotGuestDecode.Run pilot q x z n)
    (text : Text (load pilot ram) x) {pc k} :
    Trace 0x200030 (afterCall x) pc y k ↔
      ServicePilotLoadedText.Trace (load pilot ram) 0x200030 (afterCall x) pc y k :=
  continue_iff r text .done

structure Prefix (m : Bytes) (z : XSt) (n pc : Nat) (y : XSt) (k : Nat) : Prop where
  text : Text m y
  agree : decodeAt (bytes y) pc = decodeAt m pc
  bound : k ≤ n
  next : ∃ i len, decodeAt (bytes y) pc = some (i,len) ∧
    0x200030 ≤ pc ∧ 0 < len ∧ pc + len ≤ 0x2001a2 ∧
    (k = n → pc = 0x2001a1 ∧ y = z ∧ i = .ret ∧ len = 1)

theorem every_prefix (r : ServicePilotGuestDecode.Run pilot q x z n)
    (text : Text (load pilot ram) x) {pc k} (seg : Trace 0x200030 (afterCall x) pc y k) :
    Prefix (load pilot ram) z n pc y k := by
  have loaded := (trace_iff r text).1 seg
  have here := prefix_text r text loaded
  obtain ⟨bound, i, len, d, lo, rest⟩ := ServicePilotLoadedText.every_prefix ram r loaded
  have eq := here.decode_eq lo
  exact ⟨here, eq, bound, i, len, eq.trans d, lo, rest⟩

/-- CALL uses the primed state. RET is decoded at the last Invoke state,
and the translated return address selects INT in the post-RET state. -/
structure Run (m : Bytes) (x z : XSt) (n : Nat) : Prop where
  primed : Text m (prime x)
  call : Guest.Shim.Run (ingress (bytes (prime x))) 0x200000 (prime x) 0x200030 (afterCall x) 1
  invoke : Trace 0x200030 (afterCall x) 0x2001a1 z n
  ret : decodeAt (bytes z) 0x2001a1 = some (.ret,1)
  target : Guest.RetAccess.destination z = some 0x200005
  returned : Text m (leave z)
  int : decodeInt (ingress (bytes (leave z))) (Guest.RetAccess.destination z) = some (129,0x200007)
  trace_iff : ∀ {pc y k}, Trace 0x200030 (afterCall x) pc y k ↔
    ServicePilotLoadedText.Trace m 0x200030 (afterCall x) pc y k
  every_prefix : ∀ {pc y k}, Trace 0x200030 (afterCall x) pc y k → Prefix m z n pc y k

theorem live (r : ServicePilotGuestDecode.Run pilot q x z n) (text : Text (load pilot ram) x) :
    Run (load pilot ram) x z n := by
  have loaded := ServicePilotLoadedText.loaded ram r
  have primed := text.at_call r.warm
  have returned := text.at_int r
  refine ⟨primed, ?_, (trace_iff r text).2 loaded.bytes,
    ((text.at_ret r).decode_eq (by decide)).trans loaded.ret, r.target, returned, ?_,
    fun {_ _ _} => trace_iff r text, fun {_ _ _} => every_prefix r text⟩
  · rw [primed.ingress_eq]; exact loaded.call
  · rw [returned.ingress_eq]; exact loaded.int

#print axioms Text.byte
#print axioms Text.at_call
#print axioms Text.sites
#print axioms prefix_text
#print axioms trace_iff
#print axioms every_prefix
#print axioms live

end FormLang.Architecture.ServicePilotLiveDecode
