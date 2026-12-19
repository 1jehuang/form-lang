import FormLang.Machine.Supervisor

namespace FormLang.Machine.SessionReset
open Proc GateOrigins Spine Supervisor

variable {i : Inputs} {f : File} {k : Kernel.Image}

def initial (f : File) (k : Kernel.Image) (before : BootPages.RAM) (arg bp : Word) : Out :=
  ⟨k.start,⟨BootRAM.pushed f before,bp,0x16cff8⟩,[(.di,arg.toUInt32.toUInt64)]⟩

def cpu (f : File) (before : BootPages.RAM) (t : CPU) : CPU :=
  { t with f := {t.f with mem := BootRAM.setup f before} }

theorem start (h : Kernel.Admitted i f k) (sz : Sizes) (before : BootPages.RAM)
    (arg : Word) (t : CPU) :
    ∃ post, BootLong.start f arg (cpu f before t) = some (↑k.start,post) ∧
      Match f k sz 0x16d000 (initial f k before arg t.f.bp) (k.start,post) := by
  obtain ⟨post,run,di,_,_,_,_,sp,bp,mem⟩ := (BootLong.handoff h.long arg (cpu f before t)).1
  obtain ⟨s,ms,_,pc,n,enter⟩ := Kernel.entry_of_any h.start
  refine ⟨post,run,⟨rfl,?_,?_⟩,⟨.site s,ms,pc.symm,?_,?_⟩,⟨?_,?_⟩,?_⟩
  · change post.f = _
    exact (show post.f = ⟨post.f.mem,post.f.bp,post.f.sp⟩ from rfl).trans
      (by rw [mem,bp,sp]; rfl)
  · intro r v hv
    simp only [initial,List.mem_singleton,Prod.mk.injEq] at hv
    obtain ⟨rfl,rfl⟩ := hv
    exact di
  · change Observable.Visible s _
    intro r hr
    rw [enter] at hr
    change r ∈ [Reg.di] at hr
    obtain rfl := List.mem_singleton.mp hr
    exact ⟨_,rfl⟩
  · simp only [FrameAt,enter,Incoming,initial,pc,BootRAM.returnPC]
    exact ⟨by decide,by decide,Back.start _ rfl⟩
  · intro c mc x y z eq call
    have same := h.toCertified.same ms mc (eq.trans pc.symm)
    rw [same,enter] at call
    cases call
  · intro eq
    exact (Nat.ne_of_gt (h.toCertified.no_overlap ms _ (PrefixSites.present k)) (pc.trans eq)).elim
  · intro a lo hi
    have e := congrArg (fun c : Code => c.byte a) (BootRAM.fetch h.toCertified before)
    change (if 0x100000 ≤ a ∧ a < (text f).limit then TableBytes.bytes (BootRAM.pushed f before) a else 0) = _ at e
    rw [ite_eq_left ⟨lo,hi⟩] at e
    exact e

end FormLang.Machine.SessionReset
