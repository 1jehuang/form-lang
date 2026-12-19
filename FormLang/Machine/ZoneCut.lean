import FormLang.Machine.StackZone

namespace FormLang.Machine.ZoneCut
open Proc StackZone GateOrigins Spine StackBound Supervisor LocalRank

theorem bound {i f k sz top} {x : Out} {r : Route} (h : Kernel.Admitted i f k)
    (fit : Sized k sz) (sm : Ceiling top) (loc : At k sz top x r)
    (p : Needs k x.frame r) : In x.frame ∧ (∀ d, r = .site d → Room x.frame d.stmt) := by
  have good := StackRank.sound h.stack
  have limits : 0x16cf50 ≤ top ∧ top ≤ 0x16d000 := by unfold Ceiling at sm; omega
  have inc (q extra : Nat) (a : Incoming k sz top x.frame q) (b : Pending k x.frame)
      (cost : 8 + extra ≤ (StackRank.price k).entry q) :
      In x.frame ∧ 0x16cf50 + extra ≤ x.frame.sp.toNat + 3144 := by
    obtain ⟨n,_,paid,depth⟩ := arriving good fit sm a
    have := depth h.components b
    have hi := a.2.1
    unfold In
    omega
  have fr := loc.frame
  cases r with
  | startReturn | trapReturn =>
    refine ⟨?_,by intros; contradiction⟩
    simp only [FrameAt] at fr
    rw [In,fr]
    decide
  | port o =>
    have cost := good.port o loc.valid
    have min : 8 ≤ StackRank.need o := by unfold StackRank.need; split <;> decide
    exact ⟨(inc _ 0 fr p (Nat.le_trans min cost)).1,by intros; contradiction⟩
  | site s =>
    suffices In x.frame ∧ Room x.frame s.stmt from
      ⟨this.1,fun d e => Route.site.inj e ▸ this.2⟩
    by_cases ent : ∃ a n, s.stmt = .enter a n
    · obtain ⟨a,n,e⟩ := ent
      simp only [FrameAt,Needs,e,Room] at fr p ⊢
      have cost := good.entry s loc.valid a n e
      obtain ⟨inside,space⟩ := inc s.pc (8 + (frameSize n).toNat) fr p (by omega)
      exact ⟨inside,by omega⟩
    have active : Active k sz top x.frame s.owner ∧ Suspended k x.frame := by
      cases e : s.stmt <;> simp only [FrameAt,Needs,e] at fr p <;> try exact ⟨fr,p⟩
      exact (ent ⟨_,_,e⟩).elim
    obtain ⟨n,_,paid,depth⟩ := running good fit sm active.1
    have := depth h.components active.2
    obtain ⟨_,eq,hi⟩ := active.1.1
    have leave : x.frame.sp.toNat ≤ x.frame.bp.toNat ∧ x.frame.bp.toNat + 16 ≤ 0x16d000 := by omega
    refine ⟨by unfold In; omega,?_⟩
    cases e : s.stmt <;> simp only [Room] <;> first | trivial | exact leave | exact (ent ⟨_,_,e⟩).elim

end FormLang.Machine.ZoneCut
