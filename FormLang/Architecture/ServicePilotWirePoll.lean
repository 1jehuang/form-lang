import FormLang.Architecture.ServicePilotWireWindow
import FormLang.Architecture.ServicePilotSerial

/-! Apply the native serial polling projection to the exact byte transcript.
Each read index is consumed once. All bytes after a failed transfer are
suppressed. We do not claim the mailbox reaches the final state of a
completed window if only a prefix transfers, or that the UART delivers a
byte just because the modeled port operation finished. -/
namespace FormLang.Architecture.ServicePilotWirePoll
open ServicePilotWireWindow (Block Bytes volume)
open ServicePilotSerial (Input transfer batch budget error_first)

abbrev Status := Nat → UInt8
abbrev ByteOp := Bool × UInt8

def bytes : Block → List ByteOp
  | .rx bs => bs.map (false,·)
  | .tx bs => bs.map (true,·)

def ops (log : List Block) := log.flatMap bytes

def hello : Block := .tx [77,65,73,76,10]

theorem length (log : List Block) : (ops log).length = volume log := by
  induction log with
  | nil => rfl
  | cons b log ih =>
    cases b <;> simp [ops,bytes,volume,Block.data] at ih ⊢ <;> exact ih

structure Result where
  next : Nat
  success : Bool
  moved : List ByteOp

/-- A failing transfer is not an emitted or received byte. No call to
transfer occurs after the first error or timeout. -/
def pump (status : Status) (fuel : Nat) : Nat → List ByteOp → Result
  | i, [] => ⟨i,true,[]⟩
  | i, op :: rest =>
    let (j,ok) := transfer status op.1 i fuel
    if ok then
      let r := pump status fuel j rest
      {r with moved := op :: r.moved}
    else ⟨j,false,[]⟩

variable {status : Status} {fuel i j : Nat} {tx : Bool} {bs tail : List ByteOp}

private theorem low (s : Status) (tx : Bool) (i fuel : Nat) :
    i + (transfer s tx i fuel).2.toNat ≤ (transfer s tx i fuel).1 := by
  induction fuel generalizing i with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    specialize ih (i+1)
    rw [transfer]; split
    · change i+0 ≤ i+1; omega
    · split <;> split <;> first | exact Nat.le_refl _ | omega

structure Account (fuel i : Nat) (bs : List ByteOp) (r : Result) : Prop where
  start : i + r.moved.length ≤ r.next
  limit : r.next ≤ i + bs.length * fuel
  exact : r.success = true ↔ r.moved = bs
  stop : r.success = false → ∃ bad rest, bs = r.moved ++ bad :: rest

theorem account (s : Status) (fuel i : Nat) (bs : List ByteOp) :
    Account fuel i bs (pump s fuel i bs) := by
  induction bs generalizing i with
  | nil => exact ⟨Nat.le_refl _,by simp [pump],by simp [pump],by simp [pump]⟩
  | cons op bs ih =>
    have a := low s op.1 i fuel
    have b := budget s op.1 i fuel
    rw [pump]
    generalize transfer s op.1 i fuel = t at a b ⊢
    obtain ⟨j,ok⟩ := t
    cases ok
    · exact ⟨a,Nat.le_trans b (by rw [List.length_cons,Nat.succ_mul]; omega),
        by simp,fun _ => ⟨op,bs,rfl⟩⟩
    · specialize ih j
      have lo := ih.start
      have hi := ih.limit
      change i + 1 ≤ j at a
      change j ≤ i + fuel at b
      simp only [ite_true]
      refine ⟨?_,?_,?_,?_⟩
      · simp only [List.length_cons]; omega
      · simp only [List.length_cons,Nat.succ_mul]; omega
      · simp only [List.cons.injEq,true_and]; exact ih.exact
      · intro bad
        obtain ⟨v,rest,eq⟩ := ih.stop bad
        exact ⟨v,rest,congrArg (op :: ·) eq⟩

/-- Compare with the existing fixed-direction controller loop, including
its stop index and failure decision. Other fields of Input are unused. -/
theorem batch_eq (x : Input) (fuel i : Nat) (tx : Bool) (data : Bytes) :
    let r := pump x.status fuel i (data.map (tx,·))
    (r.next,r.success) = batch x tx fuel i data.length := by
  induction data generalizing i with
  | nil => rfl
  | cons v data ih =>
    simp only [List.map_cons,List.length_cons,pump,batch]
    generalize transfer x.status tx i fuel = t
    obtain ⟨j,ok⟩ := t
    cases ok
    · rfl
    · exact ih j

/-- A completed prefix leaves the next line-status index for the suffix. -/
theorem append (front : pump status fuel i bs = ⟨j,true,bs⟩) (rest : List ByteOp) :
    pump status fuel i (bs ++ rest) =
      let r := pump status fuel j rest
      {r with moved := bs ++ r.moved} := by
  induction bs generalizing i with
  | nil => cases front; rfl
  | cons op bs ih =>
    rw [pump] at front
    rw [List.cons_append,pump]
    generalize transfer status op.1 i fuel = t at front ⊢
    obtain ⟨v,ok⟩ := t
    cases ok
    · simp at front
    · simp only [ite_true] at front
      have eq : pump status fuel v bs = ⟨j,true,bs⟩ := by
        cases h : pump status fuel v bs with
        | mk last pass moved => rw [h] at front; cases front; rfl
      simp only [ite_true,ih eq,List.cons_append]

/-- A line error takes precedence even when readiness is also set. -/
theorem error_at (front : pump status (fuel+1) i bs = ⟨j,true,bs⟩)
    (bad : status j &&& 0x1e ≠ 0) (op : ByteOp) (rest : List ByteOp) :
    pump status (fuel+1) i (bs ++ op :: rest) = ⟨j+1,false,bs⟩ := by
  rw [append front,pump,error_first bad]; simp

def ready (v : UInt8) (tx : Bool) : Prop := v &&& (if tx then 0x20 else 1) ≠ 0

/-- A sufficient line-status hypothesis. It is not inferred from the
platform or claimed necessary: only the actual requested direction matters. -/
def Within (s : Status) (fuel : Nat) : Prop := ∀ i tx, ∃ k < fuel,
  ready (s (i+k)) tx ∧ ∀ l ≤ k, s (i+l) &&& 0x1e = 0

private theorem progress {k : Nat} (lt : k < fuel) (hit : ready (status (i+k)) tx)
    (clean : ∀ l ≤ k, status (i+l) &&& 0x1e = 0) : (transfer status tx i fuel).2 := by
  induction fuel generalizing i k with
  | zero => omega
  | succ n ih =>
    have no : status i &&& 0x1e = 0 := clean 0 (by omega)
    simp only [transfer,no,bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    by_cases good : status i &&& (if tx then 0x20 else 1) ≠ 0
    · rw [ite_eq_left (bne_iff_ne.mpr good)]
    · rw [ite_eq_right (fun h => good (bne_iff_ne.mp h))]
      cases k with
      | zero => exact False.elim (good hit)
      | succ k =>
        refine ih (i := i+1) (k := k) (by omega) ?_ ?_
        · rw [show i+1+k = i+k.succ by omega]; exact hit
        · intro l h; rw [show i+1+l = i+(l+1) by omega]; exact clean _ (by omega)

theorem complete (fair : Within status fuel) (i : Nat) (bs : List ByteOp) :
    ∃ j, pump status fuel i bs = ⟨j,true,bs⟩ ∧ i + bs.length ≤ j ∧ j ≤ i + bs.length*fuel := by
  have ok : (pump status fuel i bs).success := by
    induction bs generalizing i with
    | nil => rfl
    | cons op bs ih =>
      obtain ⟨k,lt,hit,clean⟩ := fair i op.1
      have h := progress lt hit clean
      rw [pump]
      generalize transfer status op.1 i fuel = t at h ⊢
      obtain ⟨j,ok⟩ := t
      change ok = true at h
      subst ok; exact ih _
  have a := account status fuel i bs
  have all := a.exact.mp ok
  have start := a.start
  rw [all] at start
  refine ⟨_,?_,start,a.limit⟩
  rw [← ok]
  exact (congrArg (fun m => Result.mk (pump status fuel i bs).next
    (pump status fuel i bs).success m) all)

theorem always_ready (fuel i : Nat) (bs : List ByteOp) :
    pump (fun _ => 0x21) (fuel+1) i bs = ⟨i+bs.length,true,bs⟩ := by
  induction bs generalizing i with
  | nil => rfl
  | cons op bs ih =>
    have eq : transfer (fun _ => 0x21) op.1 i (fuel+1) = (i+1,true) := by rw [transfer]; cases op.1 <;> rfl
    rw [pump,eq]
    simp only [ite_true,ih,List.length_cons,show i+1+bs.length = i+(bs.length+1) by omega]

theorem never_ready (fuel i : Nat) (op : ByteOp) (rest : List ByteOp) :
    pump (fun _ => 0) fuel i (op::rest) = ⟨i+fuel,false,[]⟩ := by
  rw [pump,ServicePilotSerial.timeout]; rfl

/-- A timeout or error discards every scheduled byte after it, whatever
that suffix may contain. This does not undo earlier mailbox commits. -/
theorem cutoff (h : (pump status fuel i bs).success = false) (tail : List ByteOp) :
    pump status fuel i (bs ++ tail) = pump status fuel i bs := by
  induction bs generalizing i with
  | nil => contradiction
  | cons op bs ih =>
    rw [pump] at h
    rw [List.cons_append,pump,pump]
    generalize transfer status op.1 i fuel = t at h ⊢
    obtain ⟨j,ok⟩ := t
    cases ok
    · rfl
    · simp only [ite_true] at h ⊢
      rw [ih h]

/-- The terminal writer reads THRE on the same COM1 stream, starting
immediately after the window's line-status reads. Its poll ignores line
errors, unlike the earlier protocol transfer. -/
def console (s : Status) (base : Nat) (k : Nat) : Bool := s (base+k) &&& 0x20 != 0

private theorem poll_ready {f : Nat → Bool} {k : Nat} (lt : k < fuel) (hit : f (i+k)) :
    (ServicePilotConsole.poll f i fuel).2 := by
  induction fuel generalizing i k with
  | zero => omega
  | succ n ih =>
    rw [ServicePilotConsole.poll]
    split
    · rfl
    · rename_i miss
      cases k with
      | zero => exact False.elim (miss hit)
      | succ k => exact ih (i := i+1) (k := k) (by omega) (by rw [show i+1+k = i+k.succ by omega]; exact hit)

theorem send (fair : Within status fuel) (base i n : Nat) :
    (ServicePilotConsole.send (console status base) fuel i n).2 := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    obtain ⟨k,lt,hit,_⟩ := fair (base+i) true
    have ready : console status base (i+k) := by
      rw [console,← Nat.add_assoc]
      exact bne_iff_ne.mpr hit
    simp only [ServicePilotConsole.send,poll_ready lt ready,ite_true,ih]

theorem immediate (n : Nat) : Within (fun _ => 0x21) (n+1) := by
  intro i tx
  exact ⟨0,Nat.zero_lt_succ _,show ready 0x21 tx by unfold ready; cases tx <;> decide +kernel,
    fun _ _ => show (0x21 : UInt8) &&& 0x1e = 0 by decide +kernel⟩

#print axioms cutoff
#print axioms send
#print axioms immediate
#print axioms length
#print axioms account
#print axioms batch_eq
#print axioms error_at
#print axioms complete
#print axioms always_ready
#print axioms never_ready

end FormLang.Architecture.ServicePilotWirePoll
