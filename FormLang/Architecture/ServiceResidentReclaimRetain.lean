import FormLang.Architecture.ServiceResidentReclaimRun

namespace FormLang.Architecture.ServiceResidentWitnessElf.Reclaim
open Backend.X64
open Dispatch.Low (Hit Stable touch)
open Gate (S)
open Packet (Code)
open ServiceResidentReset (address Stack Warm Written Scan Ready AtRet Clean)

private theorem spill (x : XSt) (a b v : Nat) (ne : a ≠ b) :
    let y := Dispatch.Low.put (touch x b) b v
    y.m.mem a = x.m.mem a ∧ y.r RSP = x.r RSP := by
  simp [Dispatch.Low.put,touch,X86.upd,XSt.r,ne]

private theorem off (sp a : Nat) (lo : 0x117020 + 56 ≤ sp) (away : ¬ Written sp a) :
    a ≠ sp + 16 ∧ a ≠ sp + 8 ∧ a ≠ sp - 8 := by
  unfold Written at away
  omega

private theorem push (s : S) (k a : Nat) (ok : Permit s.cpu .call)
    (ne : a ≠ s.cpu.r RSP - 8) : (act .call k s).cpu.m.mem a = s.cpu.m.mem a := by
  have mem := (BootCallSite.call_step s.cpu (s.pc+k) ok).2.2.2.1
  exact (congrFun mem a).trans (ite_eq_right ne)

private theorem sameCPU (s t : S) (pc : Nat) (e : t = ⟨pc,s.cpu⟩) :
    t.cpu.r RSP = s.cpu.r RSP := by cases e; rfl

private theorem rsp (s : S) (op : Op) (k : Nat) :
    op = .call ∨ (act op k s).cpu.r RSP = s.cpu.r RSP := by
  cases op
  case call => exact .inl rfl
  case stop =>
    have e : act .stop k s = ⟨s.pc+k-0x334,s.cpu⟩ := rfl
    exact .inr (sameCPU s _ _ e)
  all_goals exact .inr rfl

private theorem retain (s : S) (op : Op) (k : Nat) (ok : Permit s.cpu op)
    (a : Nat) (away : a ≠ s.cpu.r RSP + 16 ∧ a ≠ s.cpu.r RSP + 8 ∧ a ≠ s.cpu.r RSP - 8) :
    (act op k s).cpu.m.mem a = s.cpu.m.mem a := by
  obtain ⟨ax,dx,ne⟩ := away
  cases op
  case saveAX =>
    have e := spill s.cpu a (s.cpu.r RSP + 16) (s.cpu.r 0) ax
    exact e.1
  case saveDX =>
    have e := spill s.cpu a (s.cpu.r RSP + 8) (s.cpu.r 2) dx
    exact e.1
  case call => exact push s k a ok ne
  all_goals rfl

/-- Only CALL moves RSP. Require that each such transfer leaves the wrapper
projection, so subsequent spills cannot be relative to a shifted stack. -/
theorem Trail.outside {n s t} (p : Trail n s t) (a : Nat)
    (away : a ≠ s.cpu.r RSP + 16 ∧ a ≠ s.cpu.r RSP + 8 ∧ a ≠ s.cpu.r RSP - 8) :
    t.cpu.m.mem a = s.cpu.m.mem a := by
  induction n generalizing s with
  | zero => rw [show s = t from p]
  | succ n ih =>
    obtain ⟨safe,u,stepU,tail⟩ := p
    have eq := stepU
    simp only [step,safe.inside,ite_false] at eq
    cases site : fetch s.cpu.m.mem s.pc with
    | none => rw [site] at eq; contradiction
    | some pair =>
      obtain ⟨op,k⟩ := pair
      rw [site] at eq
      have hu : act op k s = u := Option.some.inj eq
      have frame := retain s op k (safe.permit site) a away
      have reg := rsp s op k
      rw [hu] at frame reg
      refine Eq.trans ?_ frame
      rcases reg with rfl | sp
      · have ex : exit u.pc := by rw [← hu]; exact safe.leaves site
        cases n with
        | zero => rw [show u = t from tail]
        | succ n => exact False.elim (tail.1.inside ex)
      · exact ih tail (by rw [sp]; exact away)

theorem Trail.keep {n s t} (p : Trail n s t) (h : Stack s.cpu)
    (a : Nat) (away : ¬ Written (s.cpu.r RSP) a) : t.cpu.m.mem a = s.cpu.m.mem a :=
  p.outside a (off _ _ h.lo away)

/-- In particular, wrapper phases cannot overwrite any staging word. -/
theorem Trail.staging {n s t} (p : Trail n s t) (h : Stack s.cpu) (i : Nat) :
    t.cpu.m.mem (address i) = s.cpu.m.mem (address i) := by
  have := h.hi
  exact p.outside _ (by unfold address; omega)

#print axioms Trail.outside
#print axioms Trail.staging
#print axioms Trail.keep
end FormLang.Architecture.ServiceResidentWitnessElf.Reclaim
