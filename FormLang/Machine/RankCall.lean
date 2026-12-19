import FormLang.Machine.LocalRank
import FormLang.Machine.RecordKeep

namespace FormLang.Machine.RankCall
open Proc GateOrigins Spine DepthData DepthGraph StackBound Supervisor LocalRank

theorem step {i f k sz top} {x y : Out} {d : Site}
    (h : Kernel.Admitted i f k) (fit : Sized k sz) (sm : Ceiling top)
    (loc : At k sz top x (.site d)) (allow : Spine.Allowed f top x.frame d.stmt)
    (step : Observable.Step d x y) (p : Needs k x.frame (.site d))
    (now : Call k x.frame d) {q vs} (c : d.stmt = .call q vs) : Here k y := by
  have ms : d ∈ k.sites := loc.valid
  have ev := step.2.2
  unfold Observable.eval at ev
  have post := Edges.closed h.edges ms ev
  simp only [Edges.Post, c] at post
  have pending : Pending k y.frame := by
    have act := loc.frame
    simp only [FrameAt, c] at act
    obtain ⟨lay,prior,origin,old⟩ := act
    have back := Back.call ms c lay origin old
    simp only [Needs, c] at p
    have facts := RecordChain.add h ms c (now q vs c) p
    simp only [c, Stmt.eval, Option.some.injEq] at ev
    subst y
    simp only [Spine.Allowed, c] at allow
    let g := x.frame.push (UInt64.ofNat d.fall)
    have sp : (x.frame.sp - 8).toNat = x.frame.sp.toNat - 8 :=
      UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (show 8 ≤ x.frame.sp.toNat by omega))
    obtain ⟨ret,_⟩ := push_pop x.frame (UInt64.ofNat d.fall)
    change readLE g.mem g.sp 8 = _ at ret
    change Records k g.mem x.frame.bp (readLE g.mem g.sp 8).toNat
    rw [ret,UInt64.toNat_ofNat',Nat.mod_eq_of_lt (h.bounds ms).2.2]
    apply RecordKeep.keep h fit sm back facts
    intro a ha _
    apply write_away
    intro j hj e
    change j < 8 at hj
    subst a
    rw [UInt64.toNat_add, UInt64.toNat_ofNat'] at ha
    omega
  rcases post.2.2.1 with ⟨t,mt,pc,_,en⟩ | m
  · refine LocalRank.here h (r := .site t) mt pc.symm ?_
    simpa only [Needs,en] using pending
  · obtain ⟨o,mo,e,_⟩ := (Primitives.mem_ports_iff _ _ _).mp m
    exact LocalRank.here h (r := .port o) mo e.symm pending

end FormLang.Machine.RankCall
