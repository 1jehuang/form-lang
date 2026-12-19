import FormLang.Machine.Spine
namespace FormLang.Machine.SpineEnter
open Proc Spine GateOrigins

variable {i : Inputs} {f : File} {k : Kernel.Image} {sz : Sizes} {top : Nat} {s : Site} {x y : Out}

theorem active (_h : Kernel.Admitted i f k) (sizes : Sized k sz) (sm : Ceiling top)
    (loc : At k sz top x (.site s)) (allow : Allowed f top x.frame s.stmt)
    (step : Observable.Step s x y) {n slots} (entry : s.stmt = .enter n slots) :
    Active k sz top y.frame s.owner := by
  have fit := sizes s loc.valid
  simp [entry, SlotFit.bounded] at fit
  obtain ⟨cap,rfl,le,_⟩ := fit
  have inc := loc.frame
  simp only [FrameAt, entry] at inc
  obtain ⟨_,hi,old⟩ := inc
  have ev := step.2.2
  rw [Observable.eval,entry] at ev
  rw [entry] at allow
  simp only [Allowed] at allow
  obtain ⟨b,t,m⟩ := PushGuard.entry ev le cap (by omega)
  refine ⟨⟨by omega,by omega,by omega⟩,s.pc,⟨s,loc.valid,rfl,rfl,_,_,entry⟩,?_⟩
  have bound := sm.small
  have p : y.frame.bp + 8 = x.frame.sp := by
    apply UInt64.toNat_inj.mp
    simp only [UInt64.toNat_add,UInt64.toNat_ofNat]; omega
  have saved : prev y.frame.mem y.frame.bp = x.frame.bp := by
    simp only [Stmt.eval, Option.some.injEq] at ev
    subst y
    let z := x.frame
    let g : Frame := ⟨writeLE z.mem (z.sp-8) z.bp 8,z.sp-8,z.sp-8-frameSize (sz s.owner)⟩
    obtain ⟨bp,mem⟩ := ReturnStack.saves (Observable.regs x) g 0 (args.take n) (by simp [args]; omega) 0 (by decide)
    rw [UInt64.add_zero] at mem
    let w := saveArgs (Observable.regs x) g 0 (args.take n)
    change readLE w.mem w.bp 8 = z.bp
    unfold w
    rw [bp,mem]
    exact read_write_q z.mem _ z.bp
  have same : Same x.frame.sp.toNat top x.frame.mem y.frame.mem := fun a l _ => m a (.inr l)
  unfold cont
  rw [saved,p,same.read sm (Nat.le_refl _) hi]
  apply old.keep sm
  intro a ha
  simp only [UInt64.toNat_add,UInt64.toNat_ofNat] at ha
  exact same a (by omega)

end FormLang.Machine.SpineEnter
