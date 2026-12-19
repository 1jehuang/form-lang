import FormLang.Machine.LocalRank
import FormLang.Machine.RecordKeep

namespace FormLang.Machine.RankEnter
open Proc GateOrigins Spine DepthData DepthGraph StackBound Supervisor LocalRank

theorem step {i f k sz top} {x y : Out} {d : Site}
    (h : Kernel.Admitted i f k) (fit : Sized k sz) (sm : Ceiling top)
    (loc : At k sz top x (.site d)) (allow : Spine.Allowed f top x.frame d.stmt)
    (step : Observable.Step d x y) (p : Needs k x.frame (.site d))
    {a n} (e : d.stmt = .enter a n) : Here k y := by
  have post := Edges.closed h.edges loc.valid step.2.2
  simp only [Edges.Post,e] at post
  obtain ⟨t,mt,_,next,ne,_⟩ := post
  refine LocalRank.here h (r := .site t) mt next.symm ?_
  simp only [Needs,e] at p
  have suspended : Suspended k y.frame := by
    have size := fit d loc.valid
    simp [e, SlotFit.bounded] at size
    obtain ⟨cap,rfl,le,_⟩ := size
    have inc := loc.frame
    simp only [FrameAt, e] at inc
    obtain ⟨_,hi,old⟩ := inc
    have ev := step.2.2
    rw [Observable.eval,e] at ev
    rw [e] at allow
    simp only [Allowed] at allow
    obtain ⟨b,t,m⟩ := PushGuard.entry ev le cap (by omega)
    have bound := sm.small
    have link : y.frame.bp + 8 = x.frame.sp := by
      apply UInt64.toNat_inj.mp
      simp only [UInt64.toNat_add,UInt64.toNat_ofNat]; omega
    have saved : prev y.frame.mem y.frame.bp = x.frame.bp := by
      simp only [Stmt.eval, Option.some.injEq] at ev
      subst y
      let z := x.frame
      let g : Frame := ⟨writeLE z.mem (z.sp-8) z.bp 8,z.sp-8,z.sp-8-frameSize (sz d.owner)⟩
      obtain ⟨bp,mem⟩ := ReturnStack.saves (Observable.regs x) g 0 (args.take a) (by simp [args]; omega) 0 (by decide)
      rw [UInt64.add_zero] at mem
      let w := saveArgs (Observable.regs x) g 0 (args.take a)
      change readLE w.mem w.bp 8 = z.bp
      unfold w
      rw [bp,mem]
      exact read_write_q z.mem _ z.bp
    have same : Same x.frame.sp.toNat top x.frame.mem y.frame.mem := fun a l _ => m a (.inr l)
    unfold Suspended cont
    rw [saved,link,same.read sm (Nat.le_refl _) hi]
    apply RecordKeep.keep h fit sm old p
    intro a ha
    simp only [UInt64.toNat_add,UInt64.toNat_ofNat] at ha
    exact same a (by omega)
  cases st : t.stmt <;> simp only [Needs,st] <;> try exact suspended
  exact (ne _ _ st).elim

end FormLang.Machine.RankEnter
