import FormLang.Refine

/-!
# Assumption ledger and foreign contracts

Every guarantee is a theorem *relative to* an explicit list of named
assumptions. Foreign code (unverified C, Linux syscalls, hardware timing) enters
only through a `Contract`: an implementation whose exactness is assumed rather
than proven, and is recorded in the ledger.
-/

namespace FormLang

structure Assumption where
  name : String
  stmt : Prop

abbrev Ledger := List Assumption

def Ledger.Holds (l : Ledger) : Prop := ∀ a ∈ l, a.stmt

/-- A claim together with exactly what it rests on. -/
structure Claim where
  ledger : Ledger
  concl : Prop
  proof : ledger.Holds → concl

theorem Ledger.holds_nil : Ledger.Holds [] := fun _ h => nomatch h

theorem Ledger.holds_append {l1 l2 : Ledger} : (l1 ++ l2).Holds ↔ l1.Holds ∧ l2.Holds := by
  constructor
  · intro h
    exact ⟨fun a ha => h a (List.mem_append_left _ ha), fun a ha => h a (List.mem_append_right _ ha)⟩
  · intro ⟨h1, h2⟩ a ha
    rcases List.mem_append.mp ha with h | h
    · exact h1 a h
    · exact h2 a h

/-- Claims combine; the ledger of the combination is the union of ledgers. -/
def Claim.and (c d : Claim) : Claim where
  ledger := c.ledger ++ d.ledger
  concl := c.concl ∧ d.concl
  proof h := let ⟨h1, h2⟩ := Ledger.holds_append.mp h; ⟨c.proof h1, d.proof h2⟩

/-- A proven claim (empty ledger) is an unconditional theorem. -/
theorem Claim.unconditional (c : Claim) (h : c.ledger = []) : c.concl :=
  c.proof (h ▸ Ledger.holds_nil)

/-- Weakening: adding assumptions never invalidates a claim. -/
def Claim.weaken (c : Claim) (extra : Ledger) : Claim where
  ledger := c.ledger ++ extra
  concl := c.concl
  proof h := c.proof (Ledger.holds_append.mp h).1

variable {R : Type}

/-- A foreign layer: the abstraction and code are given, but exactness is a
stated assumption (behaviour and cost), not a proof. -/
structure Contract (I L : Iface R) where
  name : String
  abs : L.St → I.St
  code : I.Op → Prog L.Op L.St

namespace Contract
variable {I L : Iface R}

def assumption (C : Contract I L) : Assumption :=
  ⟨C.name, ∀ o, Sim C.abs (exec L.step (C.code o)) (I.step o)⟩

/-- Under its ledger entry, a contract is an exact implementation. -/
def toImpl (C : Contract I L) (h : C.assumption.stmt) : Impl I L := ⟨C.abs, C.code, h⟩

/-- The cost guarantee over a foreign layer, as a ledgered claim. -/
def costClaim (C : Contract I L) (P : Prog I.Op I.St) (t : L.St) : Claim where
  ledger := [C.assumption]
  concl := ∀ h : C.assumption.stmt, cost L ((C.toImpl h).compile P) t = cost I P (C.abs t)
  proof _ := fun h => (C.toImpl h).cost_compile P t

end Contract
end FormLang
