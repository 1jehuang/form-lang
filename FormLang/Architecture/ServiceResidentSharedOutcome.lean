import FormLang.Architecture.ServiceResidentSharedReset
import FormLang.Architecture.ServiceResidentSharedLimit

namespace FormLang.Architecture.ServiceResidentWitnessElf.Nonce.Shared
open Backend.X64 (XSt)
open ServiceResidentWipe ServiceResidentBus

def Output (x : XSt) (q : List Pulse) (u : State) : Prop :=
  (∃ p s, u = .intake p s ∧ s.pc = 0x11e265 ∧ s.rx = 8 ∧ s.base.m.mem 0x11b408 ≠ 0) ∨
  ((∃ w : Scrub.S, ((∃ p a, u = .prior (.scrub p a w)) ∨ (∃ p s, u = .refusal p s w)) ∧
    w.out = some (0xf4,0x11)) ∧ u.memory = ServiceResidentWipe.wipe resident (Shared.traffic x q).1 ∧
    ServiceResidentWipe.Cleared u.memory)

private theorem endpoint {ram x ie st d q u rs v n t} (c : Cut ram x ie st d q u rs v)
    (done : Done u) (h : Timeline x ie st d n t) : u = install (traffic x q).1 t := by
  have time := (h.exact _).mp ⟨v,c.path,(effect _ _).1.mp (c.state ▸ done)⟩
  have path := c.path
  rw [time,h.actual] at path
  exact c.state.trans (congrArg _ (Option.some.inj path).symm)

theorem output {ram cpu plan x ie st d q u rs p j xs tag} (boot : Startup.Run ram cpu plan x)
    (link : Nonce.Linked x p st d j xs tag) (ok : Shared.execute x ie st d q = some (u,rs))
    (done : Done u) : Output x q u := by
  obtain ⟨v,c⟩ := Shared.cut boot ok
  rcases link with ⟨a,_,_,_,trace⟩ | ⟨i,k,n,pass,ys,a,s,r⟩
  · have eq := endpoint c done (trace ie)
    subst u
    exact .inr ⟨⟨_,.inl ⟨_,_,rfl⟩,rfl⟩,c.cleared done (by intro _ _ h; cases h)
      (by intro _ _ h; cases h)⟩
  have eq := endpoint c done (r.all ie)
  unfold Nonce.terminal at eq
  split at eq
  · subst u
    exact .inr ⟨⟨_,.inr ⟨_,_,rfl⟩,rfl⟩,c.cleared done (by intro _ _ h; cases h)
      (by intro _ _ h; cases h)⟩
  next onward =>
    have good : pass = true ∧ n ≠ 0 := by
      have h := mt (fun bad => (r.read.back bad).1) onward
      simp at h
      exact h
    have size := r.read.size
    rw [good.1,ite_eq_left rfl] at size
    refine .inl ⟨_,_,eq,(r.read.next good.1 good.2).1,r.read.count.2.1.trans size,?_⟩
    change fill (traffic x q).1 s.base.m.mem 0x11b408 ≠ 0
    rw [fill_safe _ _ _ (by decide),r.word good.1]
    exact good.2

#print axioms output
end FormLang.Architecture.ServiceResidentWitnessElf.Nonce.Shared
