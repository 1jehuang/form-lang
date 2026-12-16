import FormLang.Stage2.TermParserGuestSource

/-!
# Recovering word records from an actual no-port RET

`Records` uses exactly the wrapping record effect of `LinuxExec`. It is
useful for reasoning about a single command at a time. No hypothetical
Form run is required of the caller. The inverse proof consumes the given
native run, excluding the disjoint exit endpoint at each access and
charging at least two actual instructions per nonterminal record.
-/
namespace FormLang.Stage2.TermParserGuest
open LinuxSeed LinuxExec
open Isa (Instr MSt)

inductive Records (code : List Instr) : Int → MSt → Int → MSt → Nat → Prop where
  | refl {pc s} : Records code pc s pc s 0
  | step {pc s i dst t k} : Isa.fetch code pc = some i →
      Records code (next pc s i) (effect s i) dst t k → Records code pc s dst t (k+1)

variable {code : List Instr} {pc mid dst : Int} {s t u : MSt} {j k : Nat}

theorem Records.trans (first : Records code pc s mid u j) (last : Records code mid u dst t k) :
    Records code pc s dst t (j+k) := by
  induction first with
  | refl => simpa using last
  | step f _ ih => rw [Nat.add_right_comm]; exact .step f (ih last)

theorem Records.after (whole : Records code pc s code.length t k)
    (first : Records code pc s mid u j) : ∃ n, Records code mid u code.length t n ∧ k = j+n := by
  induction first generalizing k with
  | refl => exact ⟨k,whole,(Nat.zero_add _).symm⟩
  | step f _ ih =>
    cases whole with
    | refl => rw [Isa.fetch_end] at f; contradiction
    | step f' tail =>
      cases Option.some.inj (f.symm.trans f')
      obtain ⟨n,rest,eq⟩ := ih tail
      exact ⟨n,rest,by omega⟩

theorem Records.finish (h : Records code code.length s code.length t k) : s = t := by
  cases h with
  | refl => rfl
  | step f _ => rw [Isa.fetch_end] at f; contradiction

variable {bs : Artifact.Bytes} {id start n : Nat} {w : Window} {initial x y : State}

/-- Cancel an arbitrary fetched prefix of a complete return. -/
theorem after_native {ip stop m : Nat} {z : State} {b}
    (file : decode bs = some b)
    (first : Steps bs w.env ip x stop z m) (whole : Steps bs w.env ip x returnIP y n) :
    ∃ k, Steps bs w.env stop z returnIP y k ∧ n = m+k := by
  have endpc : fetch bs returnIP = none := by
    change decodeOp ((slice bs (0x100+0x23c) 10).map UInt8.toNat) = none
    rw [← slice_slice bs 0x100 624 0x23c 10 (by decide), (sections file).launcher]
    decide +kernel
  induction first generalizing n with
  | refl => exact ⟨n,whole,(Nat.zero_add _).symm⟩
  | step f a _ ih =>
    cases whole with
    | refl => cases endpc.symm.trans f
    | step f' a' tail =>
      cases Option.some.inj (f.symm.trans f')
      cases Option.some.inj (a.symm.trans a')
      obtain ⟨k,rest,eq⟩ := ih tail
      exact ⟨k,rest,by omega⟩

/-- Inversion for the actual record sequence, including intentional
wraps. The terminal state agrees on every guest RAM cell, not just status. -/
theorem records_of_return (g : Guest bs id start code) (lo : 0 ≤ pc) (hi : pc ≤ code.length)
    (rel : Rel w initial s x) (run : Steps bs w.env (place start pc) x returnIP y n) :
    ∃ k t, Records code pc s code.length t k ∧ Returned w initial t y start := by
  obtain ⟨_,_,file,_⟩ := g.embedded
  induction n using Nat.strongRecOn generalizing pc x s with
  | ind n ih =>
    cases f : Isa.fetch code pc with
    | none =>
      have endpc : pc = code.length := by
        simp only [Isa.fetch,ite_eq_left lo,List.getElem?_eq_none_iff] at f
        omega
      subst pc
      obtain ⟨z,steps,returned⟩ := g.finish (n := 0) ⟨x,.refl,rel⟩
      obtain ⟨_,rfl,_⟩ := run.boundary_unique file (.inl rfl) steps (.inl rfl)
      exact ⟨0,s,.refl,returned⟩
    | some i =>
      have one := g.record f rel
      split at one
      · obtain ⟨z,prefixRun,related⟩ := one
        obtain ⟨k,tail,eq⟩ := after_native file prefixRun run
        obtain ⟨min,_⟩ := ticks_bounds (g.fetched f).1 s
        obtain ⟨_,t,rest,returned⟩ := ih k (by omega) (g.range f s).1 (g.range f s).2 related tail
        exact ⟨_,t,.step f rest,returned⟩
      · obtain ⟨_,exit,_⟩ := g.failure one
        have bad := (run.boundary_unique file (.inl rfl) exit (.inr rfl)).1
        exact (show returnIP ≠ 0x177 by decide).elim bad

theorem verified_records (ok : verify bs = true) (entry : Entry w x)
    (addr : address bs 10 = some (imageBase+start)) (run : Steps bs w.env start x returnIP y n) :
    ∃ k t, Records program.code 0 (view w x) program.code.length t k ∧ Returned w x t y start := by
  obtain ⟨_,a,g⟩ := verified_guest ok
  have same : a = start := Nat.add_left_cancel (Option.some.inj (g.address.symm.trans addr))
  subst a
  exact records_of_return g (by decide : (0:Int) ≤ 0) (by omega) entry.rel run

end FormLang.Stage2.TermParserGuest
