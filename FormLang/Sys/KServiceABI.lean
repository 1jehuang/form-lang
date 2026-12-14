import FormLang.Sys.KServiceArbiter

/-! Logical machine-word interface. Trusted exclusive access to both mailboxes
and retained words is required. The declarations specify values, not Lean's
object layout, physical I/O, authenticity, reset recovery or write ordering. -/
namespace FormLang.Sys.KServiceABI
open KService KServiceSession KServicePump KServiceArbiter

structure Words where
  slots : UInt64
  aSlots : UInt64
  bSlots : UInt64
  aEpoch : UInt64
  aFuel : UInt64
  bEpoch : UInt64
  bFuel : UInt64
  turn : Bool
  deriving DecidableEq, Repr

def unpack (w : Words) : Controller :=
  ⟨⟨w.slots.toNat,w.aSlots.toNat,w.bSlots.toNat,
    ⟨w.aEpoch.toNat,w.aFuel.toNat⟩,⟨w.bEpoch.toNat,w.bFuel.toNat⟩⟩,w.turn⟩

private def pack (c : Controller) : Words :=
  let s := c.state
  ⟨.ofNat s.slots,.ofNat s.aSlots,.ofNat s.bSlots,.ofNat s.a.epoch,
    .ofNat s.a.fuel,.ofNat s.b.epoch,.ofNat s.b.fuel,c.turn⟩

theorem fits (w : Words) : Fits (unpack w).state := by
  refine ⟨w.slots.toNat_lt_size, fun i => ?_⟩
  match i with
  | 0 => exact ⟨w.aSlots.toNat_lt_size,w.aEpoch.toNat_lt_size,w.aFuel.toNat_lt_size⟩
  | 1 => exact ⟨w.bSlots.toNat_lt_size,w.bEpoch.toNat_lt_size,w.bFuel.toNat_lt_size⟩
  | _+2 => simp [State.credits, State.bank]

theorem roundtrip (c : Controller) (h : Fits c.state) : unpack (pack c) = c := by
  obtain ⟨a,b,d⟩ := h.2 0
  obtain ⟨e,f,g⟩ := h.2 1
  have z := h.1
  simp only [State.credits,State.bank] at a b d e f g
  simp [unpack,pack,Nat.mod_eq_of_lt a,Nat.mod_eq_of_lt b,
    Nat.mod_eq_of_lt d,Nat.mod_eq_of_lt e,Nat.mod_eq_of_lt f,Nat.mod_eq_of_lt g,
    Nat.mod_eq_of_lt z]

/-- No value byte survives a non-result. The channel is never a packet field. -/
def encode : Response → UInt8 × UInt8
  | .rejected => (0,0)
  | .cancelled => (1,0)
  | .invalid => (2,0)
  | .result x => (3,x)

def decode (p : UInt8 × UInt8) : Option Response :=
  if p.1 = 3 then some (.result p.2)
  else if p.2 ≠ 0 then none
  else if p.1 = 0 then some .rejected
  else if p.1 = 1 then some .cancelled
  else if p.1 = 2 then some .invalid else none

theorem canonical {p r} : decode p = some r ↔ encode r = p := by
  constructor
  · unfold decode
    split <;> try split
    all_goals repeat' split
    all_goals intro h; cases h <;> simp_all [encode,Prod.ext_iff]
  · rintro rfl; cases r <;> rfl

/-- A producer must distinguish overflow from a complete 268-byte frame.
Never truncate: overflow consumes a slot as a malformed, empty packet. -/
inductive Input where
  | overflow
  | packet (bytes : List UInt8) (bounded : bytes.length ≤ 268)

def Input.bytes : Input → List UInt8
  | .overflow => []
  | .packet bs _ => bs

abbrev Inbox := Bool → Option Input

def mail (m : Inbox) : Mail := fun i => (m i).map Input.bytes

def advance (w : Words) (m : Inbox) : Option (Bool × (UInt8 × UInt8) × Words) := do
  let (i,r,c) ← tick (unpack w) (mail m)
  return (i,encode r,pack c)

theorem exact_step {w m i p t} (h : advance w m = some (i,p,t)) :
    ∃ r, decode p = some r ∧ tick (unpack w) (mail m) = some (i,r,unpack t) := by
  cases e : tick (unpack w) (mail m) with
  | none => simp [advance,e] at h
  | some v =>
    obtain ⟨j,r,c⟩ := v
    simp [advance,e] at h
    obtain ⟨rfl,rfl,rfl⟩ := h
    obtain ⟨_,_,_,ok⟩ := delivers e
    exact ⟨r,canonical.mpr rfl, by rw [roundtrip c (poll_fits ok (fits w))]⟩

theorem idle (w : Words) (m : Inbox) : advance w m = none ↔ tick (unpack w) (mail m) = none := by
  cases h : tick (unpack w) (mail m) <;> simp [advance,h]

theorem overflow {w m i p t} (h : advance w m = some (i,p,t)) (bad : m i = some .overflow) :
    p = (0,0) ∧ (unpack t).state.bank = (unpack w).state.bank := by
  obtain ⟨r,word,step⟩ := exact_step h
  obtain ⟨_,bytes,src,ok⟩ := delivers step
  simp [mail,bad,Input.bytes] at src
  subst bytes
  obtain ⟨rejected,same⟩ := (correct ok).2.malformed_unchanged rfl
  subst r
  exact ⟨(canonical.mp word).symm,same⟩

/-- Only completed deliveries contribute frames. An idle poll contributes
nothing and leaves the retained words untouched. -/
inductive History : Words → List Frame → List (Nat × Response) → Words → Prop where
  | nil (w) : History w [] [] w
  | cons {w m i p t f r fs rs u} (ok : advance w m = some (i,p,t))
      (src : mail m i = some f) (receipt : decode p = some r)
      (tail : History t fs rs u) :
      History w (⟨i.toNat,f⟩ :: fs) ((i.toNat,r) :: rs) u

theorem History.refines {w fs rs u} (h : History w fs rs u) :
    Run (unpack w).state.bank fs rs (unpack u).state.bank ∧
    (unpack u).state.slots + fs.length = (unpack w).state.slots := by
  induction h with
  | nil => exact ⟨.nil _,rfl⟩
  | @cons w m i p t f r fs rs u ok src receipt _ ih =>
    obtain ⟨_,word,step⟩ := exact_step ok
    obtain ⟨_,_,source,a⟩ := delivers step
    rw [source] at src
    rw [word] at receipt
    cases src; cases receipt
    obtain ⟨charged,one⟩ := correct a
    refine ⟨.cons one ih.1,?_⟩
    unfold KServiceAdmission.reserve at charged
    split at charged
    · contradiction
    next available =>
      have eq := congrArg KServiceAdmission.Credits.slots (Option.some.inj charged)
      simp only [State.credits] at eq available
      have len := ih.2
      rw [List.length_cons]; omega

end FormLang.Sys.KServiceABI
