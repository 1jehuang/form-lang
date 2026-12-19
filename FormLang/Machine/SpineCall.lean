import FormLang.Machine.Spine

namespace FormLang.Machine.SpineCall
open Proc Spine GateOrigins

variable {i : Inputs} {f : File} {k : Kernel.Image} {sz : Sizes} {top : Nat}
  {s : Site} {x y : Out}

set_option linter.unusedVariables false in
theorem incoming (h : Kernel.Admitted i f k) (sizes : Sized k sz) (sm : Ceiling top)
    (loc : At k sz top x (.site s)) (allow : Allowed f top x.frame s.stmt)
    (step : Observable.Step s x y) {q vs} (cs : s.stmt = .call q vs) :
    Incoming k sz top y.frame q := by
  have ms : s ∈ k.sites := loc.valid
  have act := loc.frame
  simp only [FrameAt, cs] at act
  obtain ⟨lay,prior,origin,old⟩ := act
  have back := Back.call ms cs lay origin old
  have ev := step.2.2
  simp only [Observable.eval, cs, Stmt.eval, Option.some.injEq] at ev
  subst y
  simp only [Allowed, cs] at allow
  have sub : (x.frame.sp-8).toNat = x.frame.sp.toNat - 8 :=
    UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (show 8 ≤ x.frame.sp.toNat by omega))
  let g := x.frame.push (UInt64.ofNat s.fall)
  change Incoming k sz top g q
  have sp : g.sp.toNat = x.frame.sp.toNat - 8 := sub
  obtain ⟨_,len,hi⟩ := lay
  refine ⟨by omega,by omega,?_⟩
  obtain ⟨ret,pop⟩ := push_pop x.frame (UInt64.ofNat s.fall)
  change readLE g.mem g.sp 8 = _ at ret
  change g.sp + 8 = _ at pop
  rw [ret,pop,UInt64.toNat_ofNat',Nat.mod_eq_of_lt (h.bounds ms).2.2]
  apply back.keep sm
  intro a ha _
  apply write_away
  intro j hj e
  change j < 8 at hj
  subst a
  rw [UInt64.toNat_add, UInt64.toNat_ofNat'] at ha
  omega

theorem destination (h : Kernel.Admitted i f k) (sizes : Sized k sz) (sm : Ceiling top)
    (loc : At k sz top x (.site s)) (allow : Allowed f top x.frame s.stmt)
    (step : Observable.Step s x y) {q vs} (cs : s.stmt = .call q vs) :
    ∃ a, At k sz top y a := by
  have ms : s ∈ k.sites := loc.valid
  have ev := step.2.2
  unfold Observable.eval at ev
  have post := Edges.closed h.edges ms ev
  simp only [Edges.Post, cs] at post
  have inc := incoming h sizes sm loc allow step cs
  rw [← post.1] at inc
  rcases Progress.available h.edges ms step (by simp [cs]) with ⟨n,m,_,vis⟩ | ⟨t,mt,p,vis⟩
  · obtain ⟨o,mo,e,ar⟩ := (Primitives.mem_ports_iff _ _ n).mp m
    refine ⟨.port o,mo,e.symm,?_,?_⟩
    · subst n; exact vis
    · simpa only [FrameAt,e] using inc
  · refine ⟨.site t,mt,p,vis,?_⟩
    rcases post.2.2.1 with ⟨u,mu,pu,b,en⟩ | m
    · have eq := h.same mt mu (pu.trans p)
      subst u
      simpa only [FrameAt,en,p] using inc
    · obtain ⟨o,mo,e,_⟩ := (Primitives.mem_ports_iff _ _ _).mp m
      exact (Nat.ne_of_lt (h.no_overlap mt o mo) (e.trans p)).elim

end FormLang.Machine.SpineCall
