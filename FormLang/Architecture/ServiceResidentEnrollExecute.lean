import FormLang.Architecture.ServiceResidentEnrollInstall
import FormLang.Architecture.ServiceResidentEnrollReturned
import FormLang.Architecture.ServiceResidentEnrollBanked
import FormLang.Architecture.ServiceResidentEnrollBase
import FormLang.Architecture.ServiceResidentEnrollProtected

namespace FormLang.Architecture.ServiceResidentWitnessElf.Enroll
open Backend.X64 Sys.KResident
open ServicePilotWirePoll (Status)

/-- Terminal state at the first batch instruction. Unlike a fresh
Controller.start, R15D and the mask scratch word are actual live values. -/
structure Installed (ram : BootByteWalk.Bytes) (x : XSt) (h : Header) (v : S) : Prop where
  pc : v.pc = 0x11e428
  ports : v.bx = 0x3fd ∧ v.r12 = 0x3f8 ∧ v.bp = 0x11afce ∧ v.cx = 1
  mask : v.r15 = h.enabled
  ready : Controller.Live ram h.nonce 0 (bank h.accounts) [] (machine v)
  ring : Scheduler.Table (machine v) (Sys.Kernel.rec 15) 0
  zero : ServicePilotRecurring.counter (machine v) = 0
  saved : Prologue.Saved x (machine v)
  safe : ServiceResidentWipe.Scrub.Text (ServicePilotLiveDecode.bytes (machine v)) ∧
    Controller.CleanStage (machine v)

structure Refused (x : XSt) (p : Prime.S) (v : S) : Prop where
  pc : v.pc = 0x1003da
  ax : v.ax = 0
  caller : ServiceResident.Callee x (machine v)
  scrub : ServiceResidentBus.Certified (machine v) 0x1003da false 20523
  frame : ∀ a, Outside a → v.base.m.mem a = p.mem a

/-- Every sample is billed, including the final failing sample. The
completed zero mask is a failure of the guard, not of the RX walk. -/
structure Result (ram : BootByteWalk.Bytes) (x : XSt) (p : Prime.S) (st d : Status)
    (r : Nonce.S) (h : Header) (j : Nat) (ok : Bool) (ys : List Traffic.Op) (k : Nat) (v : S) : Prop where
  trace : Trail st d k (start r) v
  count : v.reads = j ∧ v.rx = 8+(Traffic.stream false ys).length ∧
    v.sent = Hello.bytes ++ Traffic.stream true ys
  success : ok = true → h.enabled ≠ 0 → h.Valid ∧ ys = payload h ∧
    k = 8*(j-r.reads)+208+106*h.accounts.length ∧ Installed ram x h v
  reject : ok = false ∨ h.enabled = 0 →
    k ≤ 8*(j-r.reads)+202+106*h.accounts.length ∧ Refused x p v

variable {ram : BootByteWalk.Bytes} {x : XSt} {p : Prime.S} {st d : Status} {r : Nonce.S}
  {h : Header} {i j : Nat} {ys : List Traffic.Op} {ok : Bool}

theorem Result.path {ok ys k v} (a : Result ram x p st d r h j ok ys k v) :
    run st d k (start r) = some v := a.trace.run

private theorem at_entry (pc : r.pc = 0x11e265) (eq : r.reads = i) :
    start r = point (start r).toCore 0x11e265 i r.ax r.cx r.dx r.zf false := by
  rw [← pc, ← eq]; rfl

private theorem failed {cpu plan} (boot : Startup.Run ram cpu plan x) (set : Prime.Setup x p)
    (pc : r.pc = 0x11e265) (eq : r.reads = i) (rx : r.rx = 8) (tx : r.sent = Hello.bytes)
    (path : Failed x p st d (start r).toCore 0x11e265 i j ys (overhead h))
    (bad : ok = false ∨ h.enabled = 0) :
    ∃ k v, Result ram x p st d r h j ok ys k v := by
  obtain ⟨k,v,run,le,endAt,reads,incoming,outgoing,ax,caller,ready,frame⟩ :=
    path.logged boot set r.ax r.cx r.dx r.zf false
  change v.rx = r.rx + _ at incoming
  change v.sent = r.sent ++ _ at outgoing
  rw [rx] at incoming
  rw [tx] at outgoing
  refine ⟨k,v,by rw [at_entry pc eq]; exact run,⟨reads,incoming,outgoing⟩,?_,?_⟩
  · intro pass nz
    rcases bad with fail | off
    · rw [pass] at fail; contradiction
    · exact (nz off).elim
  · intro _
    unfold overhead at le
    exact ⟨by rw [eq]; omega,endAt,ax,caller,ready,frame⟩

private theorem accepted {cpu plan} (boot : Startup.Run ram cpu plan x) (set : Prime.Setup x p)
    (pc : r.pc = 0x11e265) (eq : r.reads = i) (rx : r.rx = 8) (tx : r.sent = Hello.bytes)
    (empty : ∀ k, 0x11b800 ≤ k → k < 0x11b900 → r.base.m.mem k = 0)
    (word : r.base.m.mem 0x11b408 = h.nonce) (valid : h.Valid) {u : Core}
    (f : Flow st d (start r).toCore 0x11e265 i u 0x11e3f4 j (payload h) (overhead h))
    (a : Received x p (start r).toCore h u) :
    ∃ k v, Result ram x p st d r h j true (payload h) k v := by
  obtain ⟨ax,cx,dx,z,b,path⟩ := f.path r.ax r.cx r.dx r.zf false
  have live := banked boot.armed set valid a.active a.pack
    (fun k lo hi => (a.frame k (by omega)).trans (empty k lo hi))
    ((a.frame _ (by decide)).trans word) j ax 1 dx z b
  have actual := Trail.join path (finish_trail a.active.text st d j ax cx dx z b a.active.sp)
  refine ⟨8*(j-i)+overhead h+10,point (spill u) 0x11e428 j ax 1 dx z b,?_,?_,?_,?_⟩
  case refine_1 => rw [at_entry pc eq]; exact actual
  case refine_2 =>
    refine ⟨rfl,?_,?_⟩
    · exact f.read.trans (congrArg (fun n => n + (Traffic.stream false (payload h)).length) rx)
    · exact f.out.trans (congrArg (fun bs => bs ++ Traffic.stream true (payload h)) tx)
  case refine_3 =>
    intro _ _
    refine ⟨valid,rfl,by rw [eq]; unfold overhead; omega,rfl,⟨rfl,rfl,rfl,rfl⟩,?_,live.1,
      live.2.1,live.2.2.1,live.2.2.2,a.active.protected boot set j ax 1 dx z b⟩
    change u.si % 2^32 = h.enabled
    have cap := valid.maskFits
    rw [a.selected,Nat.mod_eq_of_lt (by omega)]
  case refine_4 => rintro (h|off); contradiction; exact (valid.enabled off).elim

theorem execute {cpu plan u l} (boot : Startup.Run ram cpu plan x) (set : Prime.Setup x p)
    (rdy : Nonce.Result (Prime.arrive x p) u st d l i true 8 h.nonce r)
    (good : good h) (w : Traffic.Walk st i (payload h) j ok ys)
    (src : ServiceResident.Raw.Follows d 8 ys) :
    ∃ k v, Result ram x p st d r h j ok ys k v := by
  obtain ⟨a,bp,word,empty⟩ := received boot set rdy
  obtain ⟨reads,rx,tx⟩ := rdy.count
  have nz : h.nonce ≠ 0 := good.elim (fun v => v.nonce) (fun v => v.1)
  obtain ⟨pc,sp,_⟩ := rdy.next rfl nz
  rw [← rx] at src
  rcases good with v | ⟨_,_,off,nil⟩
  · have path := install (c := (start r).toCore) a sp bp v word w src
    cases ok with
    | false => exact failed boot set pc reads rx tx path (.inl rfl)
    | true =>
      obtain rfl := all_ops w
      obtain ⟨_,f,post⟩ := path
      exact accepted boot set pc reads rx tx empty word v f post
  · have path := zero_mask (c := (start r).toCore) a sp bp off nil w src
    exact failed boot set pc reads rx tx (path.raise (by unfold overhead; omega)) (.inr off)

#print axioms Result.path
#print axioms execute

end FormLang.Architecture.ServiceResidentWitnessElf.Enroll