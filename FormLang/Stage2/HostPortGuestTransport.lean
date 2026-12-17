import FormLang.Stage2.HostPortGuestMonitor
import FormLang.Stage2.TermParserGuestRecords
import FormLang.Stage2.ProofDriver

/-!
# Relocate an observed guest execution to the real physical CALL

Run the same *wrapping* Form records on a second admissible translation,
using the real word values supplied by the second Entry. The return on
the first machine rules out a failed guard. The new physical return,
count, full guest output and ordinary native ADD check are conclusions.
No state agreement outside guest RAM and its 27 live homes is needed.
-/
namespace FormLang.Stage2.HostPort.Replay
open Artifact (Bytes)
open LinuxExec LinuxSeed
open TermParserGuest (Records after_native records_of_return)
open TermGuest (NoCarry checkAdds checkAdds_iff)
open ProofDriver (Same)

variable {bs : Bytes} {w u : Window} {orig initial x y z : State} {s t : Isa.MSt}
  {id start k n : Nat} {code : List Isa.Instr} {pc : Int} {i : Isa.Instr}

/-- There is no safe access assumption in the record replay. -/
theorem permitted (g : Guest bs id start code) (f : Isa.fetch code pc = some i)
    (rel : Rel u orig s y) (run : Steps bs u.env (place start pc) y returnIP z n) : allowed s i = true := by
  by_cases ok : allowed s i = true
  · exact ok
  have one := g.record f rel
  rw [ite_eq_right ok] at one
  obtain ⟨_,_,file,_⟩ := g.embedded
  obtain ⟨_,exit,_⟩ := g.failure one
  have bad := (run.boundary_unique file (.inl rfl) exit (.inr rfl)).1
  exact (show returnIP ≠ 0x177 by decide).elim bad

private theorem stopped (ok : verify bs = true) (w : Window) (x : State) :
    NoCarry bs w.env returnIP x :=
  ((checkAdds_iff (n := 0) ok).mp rfl).2

private theorem paired (ok : verify bs = true) (g : Guest bs id start code)
    (path : Records code pc s code.length t k) (old : Rel u orig s y) (new : Rel w initial s x)
    (run : Steps bs u.env (place start pc) y returnIP z n) :
    ∃ b, Steps bs w.env (place start pc) x returnIP b n ∧ Returned w initial t b start ∧
      (NoCarry bs u.env (place start pc) y → NoCarry bs w.env (place start pc) x) := by
  obtain ⟨_,_,file,_⟩ := g.embedded
  generalize stop : (code.length : Int) = last at path
  induction path generalizing x y n with
  | refl =>
    rw [← stop] at run ⊢
    have back := g.ret.ret old.toEntry
    have eq := (run.boundary_unique file (.inl rfl) back (.inl rfl)).2.2
    rw [eq]
    have pop := g.ret.ret new.toEntry
    have clear : Before bs w.env (place start code.length) x 1 := straight g.ret rfl
    exact ⟨_,pop,new.returned _,fun _ => clear.finish pop (stopped ok w _)⟩
  | step f _ ih =>
    have allowed := permitted g f old run
    obtain ⟨a,oldStep,here⟩ := g.advance f old allowed
    obtain ⟨m,suffix,count⟩ := after_native file oldStep run
    obtain ⟨b,newStep,there⟩ := g.advance f new allowed
    obtain ⟨out,rest,ret,clear⟩ := ih here there suffix stop
    rw [count]
    refine ⟨out,newStep.trans rest,ret,fun clean => ?_⟩
    exact (before_record g f old new allowed clean).finish newStep
      (clear (fun _ _ _ path => clean (oldStep.trans path)))

/-- The new Entry need not even use the same stack addresses or page
layout. Its scratch GPRs and the bytes below/above its bank may be dirty. -/
theorem relocate (ok : verify bs = true) (g : Guest bs id start code)
    (old : Entry u y) (new : Entry w x)
    (regs : ∀ r, r ≤ 26 → (view w x).regs r = (view u y).regs r)
    (input : Same (view w x).mem (view u y).mem)
    (run : Steps bs u.env start y returnIP z n) :
    ∃ b, Steps bs w.env start x returnIP b n ∧ Same (view w b).mem (view u z).mem ∧
      (checkAdds bs u.env n start y = true → checkAdds bs w.env n start x = true) := by
  have rel : Rel w x (view u y) x := ⟨new,regs,input,fun _ _ _ => rfl,fun _ _ => rfl⟩
  obtain ⟨_,_,path,answer⟩ := records_of_return g (by decide : (0:Int) ≤ 0) (by omega) old.rel run
  obtain ⟨b,steps,ret,clear⟩ := paired ok g path old.rel rel run
  refine ⟨b,steps,fun j hj => (ret.ram j hj).trans (answer.ram j hj).symm,?_⟩
  intro tested
  exact (checkAdds_iff ok).mpr ⟨⟨b,steps⟩,clear ((checkAdds_iff ok).mp tested).2⟩

end FormLang.Stage2.HostPort.Replay
