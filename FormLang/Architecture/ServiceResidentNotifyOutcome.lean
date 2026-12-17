import FormLang.Architecture.ServiceResidentNotifyIdle
import FormLang.Architecture.ServiceResidentNotifyWrite
import FormLang.Architecture.ServiceResidentNotifyCausal
import FormLang.Architecture.ServiceResidentNotifyCuts

namespace FormLang.Architecture.ServiceResidentWitnessElf.Notify
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)
open Packet (Code)
open Done (attempted wrote Delivered price)
open Sys.KResident (putLE Entry)
/-- All premises are recovered from the same visit. In particular the
processor is the one returned on the drained branch, not a new header. -/
structure Start (origin y : XSt) (count : Nat) : Prop where
  armed : Refusal.Armed origin y
  ports : Transmit.Ports y
  data : Content y.m.mem count
  zero : y.r 1 = 0
  idle : y.m.mem 0x109000 = 0

theorem start {ram f nonce st d j ops x e a v bank fs t n z origin c y}
    (p : Echo.Receipt ram f nonce st d j ops x e a v bank fs t n z)
    (m : Marker x.m.mem) (off : x.m.mem 0x109000 = 0)
    (q : Advance.Passage origin x e c [] z y) : Start origin y e.number := by
  obtain ⟨_,_,_,_,live,_,zero,_⟩ := q.drained p
  exact ⟨q.armed,q.ports,⟨marker p m q,live.seq⟩,zero,idle p off q⟩

/-- One exact prefix of a send. An unsuccessful prefix arrives directly at
the epilogue; only a complete record can restart the mask reader. -/
structure Outcome (origin y : XSt) (count : Nat) (st : Status) (i r : Nat) (out : List UInt8)
    (j : Nat) (ok : Bool) (ops : List Traffic.Op) (t : S) : Prop where
  walk : Traffic.Walk st i (Traffic.send (payload count)) j ok ops
  path : Trail st (bill st i j ok ops.length) (entry y i r out) t
  base : t.base = y
  sp : t.sp = 0x11af90
  reads : t.reads = j
  rx : t.rx = r
  sent : t.sent = out ++ ops.map Traffic.Op.byte
  success : ok = true → Mask.Start origin t
  failure : ok = false → t.pc = 0x11e450 ∧ t.cx = 0

variable {origin y : XSt} {count : Nat} {st : Status} {i r j : Nat} {out : List UInt8}
  {ok : Bool} {ops : List Traffic.Op} {t : S}

theorem Start.send (p : Start origin y count) (r : Nat) (out : List UInt8)
    (w : Traffic.Walk st i (Traffic.send (payload count)) j ok ops) :
    ∃ t, Outcome origin y count st i r out j ok ops t := by
  let s := entry y i r out
  have ready : Ready s.toCore := ⟨p.armed.code,p.ports.1,p.ports.2⟩
  obtain ⟨b,h,del,bp,go⟩ := write (cx := s.cx) ready p.data w
  obtain ⟨ax,dx,g,f,path⟩ := go s.ax s.dx s.zf s.cf
  have sp := del.sp.trans p.armed.sp
  refine ⟨_,w,path,del.base,sp,rfl,del.rx,del.sent,?_,?_⟩
  · rintro rfl
    have base : b.base = y := del.base
    have held : Mask.Held origin b :=
      ⟨sp,h.bx,h.tx,(bp rfl).trans (by change (y.r RSP + 0x3e)%2^64 = _; rw [p.armed.sp]),
        Refusal.mask_text h.code,by rw [base]; exact p.idle,by rw [base]; exact p.armed.saved⟩
    exact ⟨⟨held,rfl,rfl,rfl⟩,rfl⟩
  · rintro rfl
    exact ⟨rfl,p.zero⟩

theorem Start.total (p : Start origin y count) (st : Status) (i r : Nat) (out : List UInt8) :
    ∃ j ok ops t, Outcome origin y count st i r out j ok ops t := by
  obtain ⟨j,ok,ops,w,_⟩ := ServiceResident.Abort.finite st i _ (Traffic.send_fixed (payload count))
  exact ⟨j,ok,ops,p.send r out w⟩

theorem Outcome.stop (p : Outcome origin y count st i r out j ok ops t) : exit t.pc := by
  cases ok
  · exact Or.inr (p.failure rfl).1
  · exact Or.inl (p.success rfl).pc

#print axioms Start
#print axioms start
#print axioms Outcome
#print axioms Start.send
#print axioms Start.total
#print axioms Outcome.stop

end FormLang.Architecture.ServiceResidentWitnessElf.Notify
