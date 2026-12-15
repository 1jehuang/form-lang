import FormLang.Architecture.ServicePilotRecurring
import FormLang.Architecture.ServiceResidentStage


namespace FormLang.Architecture.ServiceResidentStage
open Backend.X64 Sys.KService ServicePilotLoadedRequest

def layout : ServicePilotRecurring.Layout :=
  ⟨0x11b6a0, 0x11af88, 0x11e713, ⟨by decide, by decide, by decide⟩,
    by decide, by decide, by decide⟩

private theorem unchanged {f : Nat → Nat} {a v : Nat} (h : f a = v) : X86.upd f a v = f := by
  funext b
  by_cases e : b = a <;> simp [X86.upd,e,h]

variable {q : Request} {x c : XSt}

private theorem sameWord {a v : Nat} (h : c.m.mem a = v) : c.setM a v = c := by
  rw [XSt.setM, unchanged h]

private theorem sameReg {a v : Nat} (h : c.r a = v) : c.set a v = c := by
  unfold XSt.r at h
  rw [XSt.set, unchanged h]

/-- The linked caller already established every write made by recurring placement. -/
theorem Handoff.fixed (h : Handoff q x c) (sp : x.r RSP = 0x11af90) :
    ServicePilotRecurring.input c q layout = c := by
  have ra : c.m.mem layout.sp = layout.ret := by have e := h.ra; rw [sp] at e; exact e
  have stack : c.r RSP = layout.sp := by rw [h.sp,sp]; rfl
  have ptr : c.r 6 = ServicePilotFrame.arena layout.dt := h.pointer
  let finish := fun y : XSt =>
    (((((y.setM layout.sp layout.ret).set 7 q.input.toNat).set 6 (ServicePilotFrame.arena layout.dt)).set
      2 q.code.length).set 1 q.code.length).set RSP layout.sp
  have done : finish c = c := by
    simp only [finish, sameWord ra, sameReg h.input.arg, sameReg ptr, sameReg h.input.len,
      sameReg h.input.gas, sameReg stack]
  unfold ServicePilotRecurring.input place
  refine Eq.trans (congrArg finish ?_) done
  -- Induct on the private placement loop's count, keeping the payload fixed.
  generalize he : q.code.length = n
  have hn : n ≤ q.code.length := Nat.le_of_eq he.symm
  clear he
  induction n with
  | zero => rfl
  | succ n ih =>
    have word := h.input.payload n hn
    rw [h.pointer] at word
    exact (congrArg (fun y : XSt => y.setM (0x11b900 + 8*n) (Sys.KInvoke.loadCode q.code n))
      (ih (by omega))).trans (sameWord word)

#print axioms Handoff.fixed
end FormLang.Architecture.ServiceResidentStage
