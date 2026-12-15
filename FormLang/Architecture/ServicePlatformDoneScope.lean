import FormLang.Architecture.ServicePlatformDoneLive

namespace FormLang.Architecture.ServicePlatformDoneScope
open Backend.X64 BootSerialReturn ServicePlatformDoneLive ServicePlatformDoneStep
open ServicePlatformInitBytes (byte)
open ServicePlatformFinalText (Linked)
open ServicePlatformDoneEntry (Ready)

private def Main (p : Nat) : Prop :=
  p = 0x101044 ∨ p = 0x101049 ∨ p = 0x10104e ∨ p = 0x10105a ∨ p = 0x10105b ∨
  p = 0x10105d ∨ p = 0x10105f ∨ p = 0x101064 ∨ p = 0x101066 ∨ p = 0x101068 ∨
  p = 0x10106a ∨ p = 0x10106b

private def Serial (p : Nat) : Prop :=
  p = 0x101031 ∨ p = 0x101033 ∨ p = 0x101037 ∨ p = 0x101038 ∨ p = 0x10103a ∨
  p = 0x10103c ∨ p = 0x10103e ∨ p = 0x101042 ∨ p = 0x101043

private structure Pushed (x : XSt) : Prop where
  sp : x.r RSP = BootWrapped.stack true
  df : x.df = false
  hit : Dispatch.Low.Hit x.m (BootWrapped.stack true) true
  ra : x.m.mem (x.r RSP) = 0x101064

private def Inv (s : S) : Prop := Linked (byte s.x) ∧
  ((Main s.pc ∧ Ready s.x) ∨ (Serial s.pc ∧ Pushed s.x))

variable {s t : S} {lsr : Nat → Nat}

private theorem push (h : Linked (byte s.x)) (r : Ready s.x) (p : s.pc = 0x10105f) :
    Off s (act s 5 (.call (-51))) ∧ Inv (act s 5 (.call (-51))) := by
  have sp : s.x.r RSP - 8 = BootWrapped.stack true := by rw [r.sp,Nat.add_sub_cancel]
  obtain ⟨stack,_,df,mem,stable⟩ := BootCallSite.call_step s.x 0x101064 (sp.symm ▸ r.hit)
  rw [sp] at stack mem
  let u : S := ⟨BootCallSite.call s.x 0x101064,0x101031,s.reads,s.log⟩
  rw [show act s 5 (.call (-51)) = u by simp only [act,p]; rfl]
  have off : Off s u := fun a ne => (congrFun mem a).trans (ite_eq_right ne)
  refine ⟨off,ServicePlatformDoneImage.call (x := s.x) (y := u.x) h off,.inr ⟨.inl rfl,stack,df.trans r.df,
    stable.hit r.hit,?_⟩⟩
  dsimp only [u]
  rw [stack,mem]; simp [X86.upd]

private theorem target {u : S} (e : step lsr s = some t) (a : step lsr s = some u)
    (b : Off s u ∧ Inv u) : Off s t ∧ Inv t := by
  rw [Option.some.inj (e.symm.trans a)]
  exact b

private theorem mainStep (h : Linked (byte s.x)) (r : Ready s.x) (m : Main s.pc)
    (e : step lsr s = some t) : Off s t ∧ Inv t := by
  obtain ⟨esi,ebx,go,_,_,lods,test,jz,call,back,copy,out,halt⟩ := ServicePlatformDoneDecode.sites h
  rcases m with p|p|p|p|p|p|p|p|p|p|p|p
  · apply target e (site lsr p (by decide) esi)
    refine ⟨fun _ _ => rfl,h,.inl ⟨?_,r.sp,r.df,r.hit⟩⟩
    simp [Main,act,p]
  · apply target e (site lsr p (by decide) ebx)
    refine ⟨fun _ _ => rfl,h,.inl ⟨?_,r.sp,r.df,r.hit⟩⟩
    simp [Main,act,p]
  · apply target e (site lsr p (by decide) go)
    refine ⟨fun _ _ => rfl,h,.inl ⟨?_,r⟩⟩
    simp [Main,act,p,jump]
  · apply target e (site lsr p (by decide) lods)
    refine ⟨fun _ _ => rfl,h,.inl ⟨?_,r.sp,r.df,r.hit⟩⟩
    change Main (s.pc + 1)
    rw [p]; unfold Main; decide
  · apply target e (site lsr p (by decide) test)
    refine ⟨fun _ _ => rfl,h,.inl ⟨?_,r.sp,r.df,r.hit⟩⟩
    simp [Main,act,p]
  · apply target e (site lsr p (by decide) jz)
    refine ⟨fun _ _ => rfl,h,.inl ⟨?_,r⟩⟩
    cases z : s.x.zf <;> simp [Main,act,p,jump,z]
  · exact target e (site lsr p (by decide) call) (push h r p)
  · apply target e (site lsr p (by decide) back)
    refine ⟨fun _ _ => rfl,h,.inl ⟨?_,r⟩⟩
    simp [Main,act,p,jump]
  · apply target e (site lsr p (by decide) copy)
    refine ⟨fun _ _ => rfl,h,.inl ⟨?_,r.sp,r.df,r.hit⟩⟩
    simp [Main,act,p]
  · apply target e (site lsr p (by decide) out)
    refine ⟨fun _ _ => rfl,h,.inl ⟨?_,r⟩⟩
    simp [Main,act,p]
  · apply target e (site lsr p (by decide) halt)
    refine ⟨fun _ _ => rfl,h,.inl ⟨?_,r⟩⟩
    simp [Main,act,p]
  · simp [step,p,guard] at e
    change none = some t at e
    cases e

private theorem serialStep (h : Linked (byte s.x)) (r : Pushed s.x) (m : Serial s.pc)
    (e : step lsr s = some t) : Off s t ∧ Inv t := by
  have range : 0x101031 ≤ s.pc ∧ s.pc < 0x101044 := by unfold Serial at m; omega
  rcases m with p|p|p|p|p|p|p|p|p
  · apply target e (port lsr h range (show fixed s.pc = some (.movAhAl,2) by rw [p]; decide))
    refine ⟨fun _ _ => rfl,h,.inr ⟨?_,r.sp,r.df,r.hit,r.ra⟩⟩
    simp [Serial,BootSerialReturn.exec,p]
  · apply target e (port lsr h range (show fixed s.pc = some (.movDx 0x3fd,4) by rw [p]; decide))
    refine ⟨fun _ _ => rfl,h,.inr ⟨?_,r.sp,r.df,r.hit,r.ra⟩⟩
    simp [Serial,BootSerialReturn.exec,p]
  · apply target e (port lsr h range (show fixed s.pc = some (.inAlDx,1) by rw [p]; decide))
    refine ⟨fun _ _ => rfl,h,.inr ⟨?_,r.sp,r.df,r.hit,r.ra⟩⟩
    simp [Serial,BootSerialReturn.exec,p]
  · apply target e (port lsr h range (show fixed s.pc = some (.testAl 32,2) by rw [p]; decide))
    refine ⟨fun _ _ => rfl,h,.inr ⟨?_,r.sp,r.df,r.hit,r.ra⟩⟩
    simp [Serial,BootSerialReturn.exec,p]
  · apply target e (port lsr h range (show fixed s.pc = some (.jz (-5),2) by rw [p]; decide))
    refine ⟨fun _ _ => rfl,h,.inr ⟨?_,r.sp,r.df,r.hit,r.ra⟩⟩
    cases z : s.x.zf <;> simp [Serial,BootSerialReturn.exec,p,jump,z]
  · apply target e (port lsr h range (show fixed s.pc = some (.movAlAh,2) by rw [p]; decide))
    refine ⟨fun _ _ => rfl,h,.inr ⟨?_,r.sp,r.df,r.hit,r.ra⟩⟩
    simp [Serial,BootSerialReturn.exec,p]
  · apply target e (port lsr h range (show fixed s.pc = some (.movDx 0x3f8,4) by rw [p]; decide))
    refine ⟨fun _ _ => rfl,h,.inr ⟨?_,r.sp,r.df,r.hit,r.ra⟩⟩
    simp [Serial,BootSerialReturn.exec,p]
  · apply target e (port lsr h range (show fixed s.pc = some (.outDxAl,1) by rw [p]; decide))
    refine ⟨fun _ _ => rfl,h,.inr ⟨?_,r.sp,r.df,r.hit,r.ra⟩⟩
    simp [Serial,BootSerialReturn.exec,p]
  · apply target e (port lsr h range (show fixed s.pc = some (.ret,1) by rw [p]; decide))
    refine ⟨fun _ _ => rfl,h,.inl ⟨?_,congrArg (· + 8) r.sp,r.df,r.hit⟩⟩
    simp [Main,BootSerialReturn.exec,r.ra]

private theorem preserve {n} (p : Path lsr s t n) (i : Inv s) : Off s t := by
  induction p with
  | refl => exact .refl _
  | step e _ ih =>
    obtain ⟨h,⟨m,r⟩|⟨m,r⟩⟩ := i
    · obtain ⟨o,j⟩ := mainStep h r m e
      exact o.trans (ih j)
    · obtain ⟨o,j⟩ := serialStep h r m e
      exact o.trans (ih j)

/-- Every successful prefix, even one ending inside an unbounded polling loop,
can change only the return word in projected memory. -/
theorem frame {lsr s t n} (h : Live s) (pc : s.pc = 0x101044) (p : Path lsr s t n) : Off s t :=
  preserve p ⟨h.text,.inl ⟨.inl pc,h.ready⟩⟩

#print axioms frame
end FormLang.Architecture.ServicePlatformDoneScope
