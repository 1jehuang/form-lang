import FormLang.Stack
import FormLang.Ledger

/-!
# End to end: properties survive every refinement step

A refinement chain (a `Tower`) runs from the top specification layer down to the
ISA model. Any state property preserved by every program at the top (for
example tenant isolation: tenant A's data never changes when tenant B runs) is
preserved by every compiled program on the machine, read through the
abstraction. The whole chain then yields a single ledgered theorem about the
machine, resting only on the ISA model and the listed assumptions.
-/

namespace FormLang
variable {R : Type}

/-- `Inv` is preserved by every program over `I`. -/
def Preserved (I : Iface R) (Rel : I.St → I.St → Prop) : Prop :=
  ∀ P : Prog I.Op I.St, ∀ s, Rel s (post I P s)

/-- **Security survives refinement**: compiled programs preserve the pulled-back property. -/
theorem Impl.preserved_compile {I L : Iface R} (A : Impl I L) {Rel : I.St → I.St → Prop}
    (h : Preserved I Rel) (P : Prog I.Op I.St) (t : L.St) :
    Rel (A.abs t) (A.abs (post L (A.compile P) t)) := by
  rw [A.post_compile]; exact h P _

theorem Tower.preserved_on_machine {I M : Iface R} (T : Tower I M) {Rel : I.St → I.St → Prop}
    (h : Preserved I Rel) (P : Prog I.Op I.St) (t : M.St) :
    Rel (T.flatten.abs t) (T.flatten.abs (post M (T.flatten.compile P) t)) :=
  T.flatten.preserved_compile h P t

/-- The top-level guarantee about the machine as a single claim: functional
property, exact cost, and the ledger it rests on (the ISA model and the rest). -/
def Tower.machineClaim {I M : Iface R} (T : Tower I M) (ledger : Ledger)
    (Rel : I.St → I.St → Prop) (h : ledger.Holds → Preserved I Rel) (P : Prog I.Op I.St) : Claim where
  ledger := ledger
  concl := ∀ t, Rel (T.flatten.abs t) (T.flatten.abs (post M (T.flatten.compile P) t)) ∧
    cost M (T.flatten.compile P) t = cost I P (T.flatten.abs t)
  proof hl := fun t => ⟨T.preserved_on_machine (h hl) P t, T.flatten.cost_compile P t⟩

end FormLang
