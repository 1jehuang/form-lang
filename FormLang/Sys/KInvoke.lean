import FormLang.Sys.KGuest
import FormLang.Sys.KScrub
import FormLang.Sys.KService

/-!
# Invocation isolation across compiled execution and arena reuse

One fixed-size private arena, filled by trusted ingress. All unrelated memory
and scratch registers are arbitrary. The trusted boundary returns only the two
result words, selects a fresh register file, then runs the compiled scrubber.
Neither timing, speculative reads, faults, nor authentication is modeled here.
-/
namespace FormLang.Sys.KInvoke
open Isa KService

abbrev guestCode := compile (gen KGuest.guest)
abbrev resetCode := compile (gen KScrub.scrub)

def loadCode (code : List UInt8) (i : Nat) := (code[i]?.getD 0).toNat

def engine : Engine := fun arg bytes =>
  (KGuest.interpret (loadCode bytes) arg.toNat 0 bytes.length bytes.length).map UInt8.ofNat

def receipt (s : MSt) : Response :=
  if s.regs 4 = 1 then .result (UInt8.ofNat (s.regs 5)) else .invalid

def prepareReset (p : Nat) (t : MSt) : MSt :=
  ⟨fun i => if i = 0 then p else if i = 1 then 256 else 0,t.mem⟩

structure Loaded (q : Request) (p : Nat) (s : MSt) : Prop where
  capacity : q.code.length ≤ 256
  arg : s.regs 0 = q.input.toNat
  base : s.regs 1 = p
  len : s.regs 2 = q.code.length
  gas : s.regs 3 = q.code.length
  own : ∀ i, i < q.code.length → s.mem (p+i) = loadCode q.code i

structure Completed (p : Nat) (s t u : MSt) (c d : Cost Res) : Prop where
  eval : Steps guestCode 0 s guestCode.length t c
  reset : Steps resetCode 0 (prepareReset p t) resetCode.length u d

private theorem relocate (m n : Nat → Nat) (a p r k : Nat)
    (same : ∀ i, i < k → m (p+i) = n (r+i)) :
    KGuest.interpret m a p k k = KGuest.interpret n a r k k := by
  induction k generalizing a p r with
  | zero => rfl
  | succ k ih =>
    have first : m p = n r := same 0 (by omega)
    rw [KGuest.interpret,KGuest.interpret,first]
    cases KGuest.step a (n r) with
    | none => rfl
    | some v =>
      refine ih v (p+1) (r+1) ?_
      intro i hi
      simpa [Nat.add_assoc,Nat.add_comm 1] using same (1+i) (by omega)

theorem terminates {q p s} (h : Loaded q p s) : ∃ t u c d, Completed p s t u c d := by
  obtain ⟨t,c,e,_⟩ := KGuest.guest_isa s (by rw [h.arg]; exact q.input.toNat_lt)
  obtain ⟨u,r,_⟩ := KScrub.scrub_isa (prepareReset p t)
  exact ⟨t,u,c,_,e,r⟩

/-- Every completed pair of runs, not just the witnesses of termination. -/
theorem contract {q p s t u c d} (h : Loaded q p s) (run : Completed p s t u c d) :
    receipt t = (engine q.input q.code).elim .invalid Response.result ∧
    t.mem = s.mem ∧ c.get .instr ≤ 19*q.code.length + 12 ∧
    d = KScrub.scrubCost 256 ∧
    ∀ j, u.mem j = if p ≤ j ∧ j < p+256 then 0 else s.mem j := by
  obtain ⟨t',c',e,g⟩ := KGuest.guest_isa s (by rw [h.arg]; exact q.input.toNat_lt)
  obtain ⟨rfl,rfl⟩ := Steps.det (by simp [fetch]) run.eval e
  obtain ⟨u',r,clear,_⟩ := KScrub.scrub_isa (prepareReset p t)
  have eq := Steps.det (by simp [fetch]) run.reset r
  refine ⟨?_,g.memory,?_,eq.2,?_⟩
  · have out := g.output
    rw [h.arg,h.base,h.len,h.gas,relocate _ (loadCode q.code) _ p 0 _
      (by simpa using h.own)] at out
    unfold receipt engine
    simp only [out.status,out.result]
    cases KGuest.interpret (loadCode q.code) q.input.toNat 0 q.code.length q.code.length <;> rfl
  · have a := g.instructions
    have b := g.loads
    rw [h.len,h.gas] at b; omega
  · intro j
    rw [eq.1,clear]
    simp [prepareReset,g.memory]

theorem isolation {q p r s t u v w z c d e f}
    (a : Loaded q p s) (b : Loaded q r v)
    (x : Completed p s t u c d) (y : Completed r v w z e f) :
    receipt t = receipt w ∧ ∀ i, i < 256 → u.mem (p+i) = 0 ∧ z.mem (r+i) = 0 := by
  have h := contract a x
  have g := contract b y
  refine ⟨h.1.trans g.1.symm,?_⟩
  intro i hi
  rw [h.2.2.2.2,g.2.2.2.2,ite_eq_left (by omega),ite_eq_left (by omega)]
  exact ⟨rfl,rfl⟩

end FormLang.Sys.KInvoke
