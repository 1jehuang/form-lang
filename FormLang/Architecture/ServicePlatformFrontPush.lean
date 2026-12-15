import FormLang.Architecture.ServicePlatformFrontStep

namespace FormLang.Architecture.ServicePlatformFrontPush
open Backend.X64 ServicePlatformFrontStep ServicePlatformFrontDecode ServicePlatformFrontSave

private theorem pushes {m : BootByteWalk.Bytes} (txt : ServicePlatformYieldText.Text m) (x : XSt) :
    Path m ⟨x,0x100246,0,[]⟩ ⟨execL (BootInterrupt.regs.map .push) x,0x10025d,0,[]⟩ 15 := by
  obtain ⟨a,b,c,d,e,f,g,h,i,j,k,l,n,o,p⟩ := saves txt
  exact .step a (.step b (.step c (.step d (.step e (.step f (.step g (.step h
    (.step i (.step j (.step k (.step l (.step n (.step o (.step p (.refl _)))))))))))))))

theorem push {m : BootByteWalk.Bytes} (txt : ServicePlatformYieldText.Text m) (x : XSt)
    (cs : x.m.mem (x.r RSP + 24) = 0x23) :
    Path m (start x) ⟨flags (BootInterrupt.save x) false true,0x10025d,0,[]⟩ 18 := by
  obtain ⟨a,b,c⟩ := head txt
  rw [← ServicePlatformFrontSave.saved]
  refine .step a (.step b ?_)
  change Path m ⟨ServicePlatformFrontStep.cmp (BootInterrupt.cld x) (x.m.mem (x.r RSP + 24)) 0x23,0x100240,0,[]⟩ _ 16
  rw [cs]
  exact .step c (pushes txt (flags (BootInterrupt.cld x) false true))

#print axioms push
end FormLang.Architecture.ServicePlatformFrontPush
