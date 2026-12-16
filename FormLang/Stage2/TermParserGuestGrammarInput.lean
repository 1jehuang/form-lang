import FormLang.Stage2.TermParserGuestGrammarStack

/-! The remaining line, its delimiter triple and every following line stay
on the guest tape. `Input.read` recovers the *typed* token from the numeric
branch test. Spaces before an LF or NUL do not start an application. -/
namespace FormLang.Stage2.TermParserGuest.Grammar
open TermSource SelfHost SelfHost.Stage1

structure Env where
  tab : Table
  quotes : Nat → Prop
  mode : TermKernel.Mode
  snap : TermQuote.Snapshot

structure Context where
  e : Env
  g : Globals
  decl : Nat
  name : Nat
  last : Bool
  gap : Bool
  rest : Bytes

def Context.trailer (c : Context) : Bytes := (if c.last then 0 else 10) :: 0 :: c.gap.toNat :: c.rest

structure Input (c : Context) (ts : Tape) (mem : Mem) (p : Nat) : Prop where
  lo : 2300000 ≤ p
  quotes : ∀ i b, ⟨.reflect i,b⟩ ∈ ts → c.e.quotes i
  words : ∃ vs, Wire c.e.tab ts vs ∧ At mem p (vs ++ c.trailer) ∧
    p + (vs ++ c.trailer).length ≤ 4700000

variable {c : Context} {ts : Tape} {a : Tag} {b : Bool} {mem mem' : Mem} {p : Nat}

theorem Input.frame (h : Input c ts mem p)
    (keep : ∀ i, 2300000 ≤ i → i < 4700000 → mem' i = mem i) : Input c ts mem' p := by
  obtain ⟨vs,w,data,hi⟩ := h.words
  exact ⟨h.lo,h.quotes,vs,w,At_frame data fun i low high => keep _
    (Nat.le_trans h.lo low) (Nat.lt_of_lt_of_le high hi),hi⟩

theorem Input.cons (h : Input c (⟨a,b⟩ :: ts) mem p) :
    mem p = tagCode a ∧ Arg c.e.tab a (mem (p+1)) ∧ mem (p+2) = b.toNat ∧
    Input c ts mem (p+3) := by
  obtain ⟨_,w,data,hi⟩ := h.words
  cases w with
  | cons arg tail =>
    simp only [List.cons_append,At_cons] at data
    obtain ⟨tag,r,spaced,rest⟩ := data
    have low := h.lo
    refine ⟨tag,r.symm ▸ arg,spaced,by omega,fun i d m => h.quotes i d (.tail _ m),
      _,tail,rest,?_⟩
    simp only [List.cons_append,List.length_cons] at hi
    omega

theorem Input.tag (h : Input c (⟨a,b⟩ :: ts) mem p) : mem p = tagCode a := h.cons.1

theorem Input.arg (h : Input c (⟨a,b⟩ :: ts) mem p) : Arg c.e.tab a (mem (p+1)) := h.cons.2.1

theorem Input.next (h : Input c (⟨a,b⟩ :: ts) mem p) : Input c ts mem (p+3) := h.cons.2.2.2

theorem Input.nil (h : Input c [] mem p) : mem p = (if c.last then 0 else 10) ∧
    mem (p+2) = c.gap.toNat ∧ At mem (p+3) c.rest ∧ p+3+c.rest.length ≤ 4700000 := by
  obtain ⟨_,w,data,hi⟩ := h.words
  cases w
  simp only [List.nil_append,Context.trailer,At_cons,List.length_cons] at data hi
  exact ⟨data.1,data.2.2.1,data.2.2.2,by omega⟩

/-- The LF and NUL tests can only consume the *entire* current line. -/
def Decode (n : Nat) (ts : Tape) : Prop := match n with
  | 0 | 10 => ts = []
  | 1 => ∃ x b rest, ts = ⟨.ident x,b⟩ :: rest
  | 2 => ∃ x b rest, ts = ⟨.sort x,b⟩ :: rest
  | 4 => ∃ b rest, ts = ⟨.binder false,b⟩ :: rest
  | 5 => ∃ b rest, ts = ⟨.binder true,b⟩ :: rest
  | 7 => ∃ b rest, ts = ⟨.decl .defn,b⟩ :: rest
  | 8 => ∃ b rest, ts = ⟨.decl .thm,b⟩ :: rest
  | 9 => ∃ b rest, ts = ⟨.byKw,b⟩ :: rest
  | 11 => ∃ b rest, ts = ⟨.termKw,b⟩ :: rest
  | 12 => ∃ x b rest, ts = ⟨.reflect x,b⟩ :: rest
  | 40 => ∃ b rest, ts = ⟨.lpar,b⟩ :: rest
  | 41 => ∃ b rest, ts = ⟨.rpar,b⟩ :: rest
  | 44 => ∃ b rest, ts = ⟨.comma,b⟩ :: rest
  | 45 => ∃ b rest, ts = ⟨.arrow,b⟩ :: rest
  | 58 => ∃ b rest, ts = ⟨.colon,b⟩ :: rest
  | 61 => ∃ b rest, ts = ⟨.assign,b⟩ :: rest
  | 62 => ∃ b rest, ts = ⟨.maps,b⟩ :: rest
  | _ => False

theorem Input.read {n : Nat} (h : Input c ts mem p) (eq : mem p = n) : Decode n ts := by
  subst n
  cases ts with
  | nil => rw [h.nil.1]; split <;> rfl
  | cons t ts =>
    obtain ⟨t,b⟩ := t
    rw [h.tag]
    cases t with
    | decl k => cases k <;> exact ⟨_,_,rfl⟩
    | binder k => cases k <;> exact ⟨_,_,rfl⟩
    | sort | reflect | ident => exact ⟨_,_,_,rfl⟩
    | _ => exact ⟨_,_,rfl⟩

def CanApply (n gap : Nat) := gap ≠ 0 ∧ (n = 1 ∨ n = 2 ∨ n = 12 ∨ n = 40)

theorem Input.apply_iff (h : Input c ts mem p) :
    follows ts = .apply ↔ CanApply (mem p) (mem (p+2)) := by
  cases ts with
  | nil => rw [h.nil.1]; split <;> simp [follows,CanApply]
  | cons t ts =>
    obtain ⟨t,b⟩ := t
    rw [h.tag,h.cons.2.2.1]
    cases t with
    | decl k => cases k <;> simp [follows,CanApply,tagCode,TermKernel.Kind.opcode]
    | binder k => cases k <;> simp [follows,CanApply,tagCode,closeOp]
    | _ => cases b <;> simp [follows,CanApply,tagCode]

theorem Input.stop (h : Input c ts mem p) (arrow : mem p ≠ 45)
    (done : ¬CanApply (mem p) (mem (p+2))) : follows ts = .stop := by
  have no := mt h.apply_iff.mp done
  unfold follows at *
  split at no <;> first | rfl | exact False.elim (no rfl) | exact False.elim (arrow h.tag)

end FormLang.Stage2.TermParserGuest.Grammar
