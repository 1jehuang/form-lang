import FormLang.Architecture.ServiceResidentAbortSite

namespace FormLang.Architecture.ServiceResident.Abort
open Backend.X64 ServiceResidentWitnessElf
open ServiceResidentWipe (observe route memory wipe)
open ServicePilotLiveDecode (bytes)

/-- Allow read_bytes call spills and ticket locals, stopping before the saved frame. -/
structure Locals (v z : XSt) : Prop where
  sp : z.r RSP = v.r RSP
  flag : z.r 14 = v.r 14
  off : ∀ a, a < 0x11af60 ∨ 0x11afe8 ≤ a → z.m.mem a = v.m.mem a

theorem Locals.refl (v : XSt) : Locals v v := ⟨rfl, rfl, fun _ _ => rfl⟩

theorem Locals.restore {x v z : XSt} (l : Locals v z) (sp : v.r RSP = 0x11af90)
    (saved : Prologue.Saved x v) (zero : v.r 14 = 0) :
    Return.Post z (fail z) false ∧ Callee x (Return.afterRet (fail z)) ∧
    (let w := Return.afterRet (fail z)
     observe resident (route resident (UInt32.ofNat (w.r 0))) (memory (wipe resident (bytes w))) = some 0x11 ∧
     wipe resident (bytes w) = wipe resident (bytes v)) := by
  obtain ⟨post, callee, status⟩ := Abort.restore (l.sp.trans sp)
    (saved.transport fun a lo _ => l.off a (.inr lo)) (l.flag.trans zero)
  refine ⟨post, callee, status, ?_⟩
  rw [post.same]
  funext a
  rw [ServiceResidentWipe.exact Return.wipeCode, ServiceResidentWipe.exact Return.wipeCode]
  split
  · rfl
  · next h =>
      unfold ServiceResidentWipe.Written ServiceResidentWipe.Scanned at h
      simp only [bytes, Scrub.Low.byte, l.off (cell a) (by unfold cell; omega)]

#print axioms Locals.refl
#print axioms Locals.restore
end FormLang.Architecture.ServiceResident.Abort
