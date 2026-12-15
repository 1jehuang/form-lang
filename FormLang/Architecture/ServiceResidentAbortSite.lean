import FormLang.Architecture.ServiceResidentExit

namespace FormLang.Architecture.ServiceResident.Abort
open Backend.X64 ServiceResidentWitnessElf
open ServiceResidentWipe (observe route memory wipe)
open ServicePilotLiveDecode (bytes)

/-- MOV ECX,R14D at 0x11e77c, followed by JMP to the common return at 0x11e450. -/
theorem site : (resident.extract 0x1877c 0x18784 ==
    (⟨#[0x44,0x89,0xf1,0xe9,0xcc,0xfc,0xff,0xff]⟩ : ByteArray)) = true ∧
    Traffic.rel32 (Traffic.read resident) 0x77f = 0x450 := by
  refine ⟨?_, Traffic.routes.ackFail.2.2.2.2.2⟩
  simp only [checked_slice]
  decide +kernel

def fail (y : XSt) := y.set 1 (y.r 14 % 2^32)

theorem restore {x y : XSt} (sp : y.r RSP = 0x11af90) (saved : Prologue.Saved x y)
    (zero : y.r 14 = 0) : Return.Post y (fail y) false ∧ Callee x (Return.afterRet (fail y)) ∧
    (let w := Return.afterRet (fail y)
     observe resident (route resident (UInt32.ofNat (w.r 0))) (memory (wipe resident (bytes w))) = some 0x11) := by
  have post : Return.Post y (fail y) false := Return.common sp saved.ra rfl rfl (by rw [fail, zero]; rfl)
  refine ⟨post, ?_, ?_⟩
  · obtain ⟨b,p,t,u,v,w⟩ := post.reloads
    exact ⟨post.sp,b.trans saved.rbx,p.trans saved.rbp,t.trans saved.r12,
      u.trans saved.r13,v.trans saved.r14,w.trans saved.r15⟩
  · dsimp only
    rw [post.branch, post.same]
    exact post.terminal.status

#print axioms site
#print axioms restore
end FormLang.Architecture.ServiceResident.Abort
