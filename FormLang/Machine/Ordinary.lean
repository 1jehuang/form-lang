import FormLang.Machine.Supervisor
import FormLang.Machine.SpineCall
import FormLang.Machine.SpineEnter
import FormLang.Machine.SpineBody
import FormLang.Machine.SpineClear
import FormLang.Machine.SpineResume
import FormLang.Machine.OnlyFault

namespace FormLang.Machine.Supervisor
open Proc GateOrigins Spine
variable {i : Inputs} {f : File} {k : Kernel.Image} {sz : Sizes} {top : Nat}
    {d : Site} {x y : Out} {p u : Native} {r : Route}

private theorem member (k : Kernel.Image) (r : Route) : r ∈ routes k ↔ Valid k r := by
  cases r <;> simp [routes, List.mem_map, Valid, Primitives.Op.present]

theorem select (h : Kernel.Admitted i f k) (a : At k sz top x r) : locate k x.pc = some r := by
  unfold locate
  generalize e : (routes k).find? _ = opt
  cases opt with
  | none =>
    have := List.find?_eq_none.mp e _ ((member _ _).mpr a.valid)
    simp [a.pc] at this
  | some t =>
    have ht := (member _ _).mp (List.mem_of_find?_eq_some e)
    have b := List.find?_some e
    have pe := beq_iff_eq.mp b
    rw [GateOrigins.unique h.toCertified ht a.valid (pe.trans a.pc)]

theorem Match.intact (link : Match f k sz top x p) : PhysicalFetch.intact f p.2.f.mem := by
  rw [link.agree.2.1]; exact link.text

private theorem landing (h : Kernel.Admitted i f k) (sizes : Sized k sz) (sm : Ceiling top)
    (loc : At k sz top x (.site d)) (ok : Allowed f top x.frame d.stmt)
    (step : Observable.Step d x y) (live : PrefixSites.Live k p) (pc : p.1 = d.pc)
    (low : Proc.run (text f) d.cost p.1 p.2 = some u) (endpc : u.1 = y.pc) :
    (∃ a, At k sz top y a) ∧ PrefixSites.Live k u := by
  by_cases leave : ∃ v, d.stmt = .leave v
  · obtain ⟨v,l⟩ := leave
    have stack := loc.frame
    simp only [FrameAt,l] at stack
    obtain ⟨_,prior,_,back⟩ := stack
    have ev := step.2.2
    simp only [Observable.eval,l,Stmt.eval,Option.some.injEq] at ev
    subst y
    exact SpineResume.resume (p := u) h back endpc (.inl ⟨_,rfl⟩)
  have n : ∀ v, d.stmt ≠ .leave v := fun v a => leave ⟨v,a⟩
  refine ⟨?_, PrefixSites.advance h.toCertified h.windows loc.valid step n pc low endpc live⟩
  by_cases call : ∃ q vs, d.stmt = .call q vs
  · obtain ⟨_,_,c⟩ := call
    exact SpineCall.destination h sizes sm loc ok step c
  apply SpineBody.within h sizes sm loc ok step _ ⟨fun q vs c => call ⟨q,vs,c⟩,n⟩
  by_cases entry : ∃ n l, d.stmt = .enter n l
  · obtain ⟨_,_,e⟩ := entry
    exact SpineEnter.active h sizes sm loc ok step e
  apply SpineBody.active h sizes sm loc ok step
  cases e : d.stmt <;> try trivial
  · exact (entry ⟨_,_,e⟩).elim
  · exact (call ⟨_,_,e⟩).elim
  · exact (leave ⟨_,e⟩).elim

/-- Failure of the real byte engine from this cutpoint is *exactly* a
divide or remainder by zero; it cannot be a decoder miss or bad transfer. -/
theorem fault (h : Kernel.Admitted i f k) (sizes : Sized k sz) (sm : Ceiling top)
    (link : Match f k sz top x p) (loc : At k sz top x (.site d))
    (ok : Allowed f top x.frame d.stmt) :
    PhysicalFetch.run f d.cost p.1 p.2 = none ↔ OnlyFault.DE d.stmt x.frame := by
  have cut := SpineClear.before h sizes sm loc ok link.agree link.intact
  have pos : p.1 = d.pc := link.agree.1.trans loc.pc
  rw [PhysicalFetch.run_eq_of_safe link.intact cut,pos,Site.cost,
    OnlyFault.accepted_iff _ (valid_of_chain h.translated (show d ∈ k.sites from loc.valid)),
    link.agree.2.1]

theorem ordinary (h : Kernel.Admitted i f k) (sizes : Sized k sz) (sm : Ceiling top)
    (link : Match f k sz top x p) (loc : At k sz top x (.site d))
    (ok : Allowed f top x.frame d.stmt) (s : TrapReturn.Saved) (e : Sample) (b : Ports.Bank) :
    SameOutput f k sz top (sourceAt k e b x (.site d)) (targetAt f k s e b p (.site d)) := by
  have cut := SpineClear.before h sizes sm loc ok link.agree link.intact
  have textEq := PhysicalFetch.run_eq_of_safe link.intact cut
  have pos : p.1 = d.pc := link.agree.1.trans loc.pc
  have mem : d ∈ k.sites := loc.valid
  cases src : Observable.eval d x with
  | none =>
    have fail := (Observable.fault h.translated mem link.agree pos loc.visible).mpr src
    simp only [sourceAt,targetAt,textEq,fail,src]
    rw [link.agree.1,link.agree.2.1]
    exact ⟨.outside trivial link.text,rfl,rfl⟩
  | some y =>
    have step : Observable.Step d x y := ⟨loc.pc,loc.visible,src⟩
    obtain ⟨u,run,agree⟩ := Observable.single_step h.translated mem link.agree step
    obtain ⟨where',flags⟩ := landing h sizes sm loc ok step link.live pos run agree.1
    have clean := (PhysicalFetch.of_safe link.intact cut).2 u.1 u.2 (textEq.trans run)
    rw [agree.2.1] at clean
    simp only [sourceAt,targetAt,textEq,run,src]
    exact ⟨.inside ⟨agree,where',flags,clean⟩,rfl,rfl⟩

end FormLang.Machine.Supervisor
