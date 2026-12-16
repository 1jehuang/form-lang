import FormLang.Architecture.ServiceResidentDoneTransfer
import FormLang.Architecture.ServiceResidentDoneClock
import FormLang.Architecture.ServiceResidentMaskReturn

namespace FormLang.Architecture.ServiceResidentWitnessElf.Done
open Backend.X64 Sys.KResident
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)

/-- At the saved caller, the status in EAX distinguishes an entire
reply from a transmitted strict prefix. No mask input bytes are reread. -/
structure Returned (x : XSt) (s : S) (j : Nat) (ok : Bool) (ops : List Traffic.Op) (t : S) : Prop where
  pc : t.pc = 0x1003da
  stack : t.sp = 0x11b020
  result : t.ax = if ok then 1 else 0
  saved : ServiceResident.Callee x (machine t)
  memory : t.base.m.mem = s.base.m.mem
  reads : t.reads = j
  rx : t.rx = s.rx
  sent : t.sent = s.sent ++ ops.map Traffic.Op.byte

theorem returned {st d f count x j ok ops} {s : S} (t : Text s.base.m.mem)
    (data : Content s.base.m.mem count) (tx : Mask.Text s.base.m.mem)
    (saved : Prologue.Saved x s.base) (pc : s.pc = 0x11e989) (sp : s.sp = 0x11af90)
    (cx : s.cx = 0) (p : Traffic.Walk st s.reads (Traffic.send (done count)) j ok ops) :
    ∃ u, Clock st d f s (bill st s.reads j ok ops.length) u ∧ Returned x s j ok ops u := by
  obtain ⟨b,h,e⟩ := transfer (c := s.toCore) t data p
  obtain ⟨ax,dx,z,g,q⟩ := e s.ax s.dx s.zf s.cf
  have eq : point s.toCore 0x11e989 s.reads s.ax 0 s.dx s.zf s.cf = s := by
    rw [←pc,←cx]; rfl
  rw [eq] at q
  obtain ⟨u,r,here,stack,code,mem,reads,rx,out,callee⟩ :=
    Mask.ret_code (st := st) (d := d) (i := j) (c := b) (ax := ax) (cx := if ok then 1 else 0)
      (dx := dx) (z := z) (f := g) (by rw [h.base]; exact tx) (h.sp.trans sp)
      (by rw [h.base]; exact saved)
  have steps : Flow st d f (bill st s.reads j ok ops.length-9+9) s u :=
    .join (.tx q) (.cpu (.cpu r))
  have enough : 9 ≤ bill st s.reads j ok ops.length := by
    obtain ⟨a,b⟩ := bound p
    cases ok
    · exact Nat.le_trans (by decide : 9 ≤ 17) (b rfl).2.1
    · exact Nat.le_trans (by decide : 9 ≤ 181) (a rfl).2.1
  rw [Nat.sub_add_cancel enough] at steps
  refine ⟨u, steps.clock (.inl here), here,stack,?_,callee,?_,reads,rx.trans h.rx,out.trans h.sent⟩
  · rw [code]; cases ok <;> rfl
  · rw [mem,h.base]

#print axioms returned

end FormLang.Architecture.ServiceResidentWitnessElf.Done
