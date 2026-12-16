import FormLang.Architecture.ServiceResidentEnrollRow

namespace FormLang.Architecture.ServiceResidentWitnessElf.Enroll
open Backend.X64 Sys.KResident
open ServicePilotWirePoll (Status)

open ServiceResidentPacked (write)

attribute [local irreducible] putAccount write

/-- Proof interface for the enabled case, with the packed register file
left unchanged at all inactive slots. Used before traversing the tail. -/
def Enabled (x : XSt) (p : Prime.S) (m i : Nat) (c : Core) (b : Sys.KService.Account) :=
  Segment x p c (front i) (Traffic.receive (putAccount b)) 112 (front (i+1))
    (fun u => Row x p m (i+1) u ∧ u.base = write c.base (0x11b800+16*i) (putAccount b))

def Each (x : XSt) (p : Prime.S) (m : Nat) := ∀ ⦃i c⦄, Row x p m i c → i < 16 →
  testBit m i = true → ∀ b, Enabled x p m i c b

variable {x : XSt} {p : Prime.S} {m i : Nat} {c : Core} {ps : Store}

/-- Induct on remaining slots, consuming an account only when the linked
BT takes its carry branch. Failed partial rows cannot reach later slots. -/
theorem traverse (one : Each x p m) (a : Row x p m i c) (fit : m < 2^16) (le : i ≤ 16)
    (ids : ps.map Prod.fst = remaining m i) :
    Segment x p c (front i) (records ps) (6*(16-i)+106*ps.length) 0x11e31b
      (fun u => Row x p m 16 u ∧ u.base = scatter c.base ps) := by
  induction fuel : 16-i generalizing i c ps with
  | zero =>
    obtain rfl : i = 16 := by omega
    rw [last] at ids
    obtain rfl := List.map_eq_nil_iff.mp ids
    exact Segment.hop (c := c) (v := c) (P := fun u => Row x p m 16 u ∧ u.base = scatter c.base [])
      (fun st d j => Path.refl st d c 0x11e31b j) rfl rfl ⟨a,rfl⟩
  | succ n ih =>
    have lt : i < 16 := by omega
    rw [choose fit lt] at ids
    split at ids
    next yes =>
      cases ps with
      | nil => contradiction
      | cons head tail =>
        rcases head with ⟨r,b⟩
        obtain ⟨rfl,rest⟩ : r = i ∧ tail.map Prod.fst = remaining m (i+1) := List.cons.inj ids
        rw [records_cons, List.length_cons,show 6*(n+1)+106*(tail.length+1) =
          112+(6*n+106*tail.length) by omega]
        apply Segment.then (one a lt yes b)
        intro u hu
        apply Segment.map (ih hu.1 (by omega) rest (by omega))
        intro v post
        exact ⟨post.1,by rw [post.2,hu.2]; rfl⟩
    next no =>
      rw [show 6*(n+1)+106*ps.length = 6+(6*n+106*ps.length) by omega]
      refine Segment.then (ops := []) (more := records ps) (a.disabled lt (by simpa using no)) ?_
      intro u hu
      apply Segment.map (ih hu.1 (by omega) ids (by omega))
      intro v post
      exact ⟨post.1,by rw [post.2,hu.2]⟩

#print axioms traverse

end FormLang.Architecture.ServiceResidentWitnessElf.Enroll
