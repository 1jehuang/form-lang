import FormLang.Architecture.ServicePilotBootWindow

/-! Tenant B's slot at raw pilot call boundaries. The invariant preserves any
incoming value. Only the initial reset supplies the zero value. -/
namespace FormLang.Architecture.ServicePilotPeerIdle
open Backend.X64 Backend.X64.Scrub Sys.KService Sys.KServiceMailbox
open BootByteWalk (Bytes)
open Sys.X86Trap (St)
open Dispatch.Low (Hit)
open ServicePilotReset (suspended Ready enter)
open ServicePilotReturn (order prepared leave cleanup finish)
open ServicePilotHistory (Setup Schedule Round History)
open ServicePilotRetirement (pilot_checks)
open ServicePilotNormal (Execution)
open ServicePilotRestoreRaw (off)

variable {x y z out : XSt} {q : Request} {n : Nat} {ram : Bytes}

private theorem away : ServicePilotDeliveredAD.OffTables 0x113000 := by
  intro t; cases t <;> simp only [ServicePilotDenied.TableByte, Sys.KBootPages.root] <;> omega

/-- Match the actual reset witness before using the scrub frame and final POPs. -/
private theorem reset {b : ByteArray} (ok : ServicePilotRetirement.Checks b) (h : Ready x)
    (hits : ∀ k, k < 6 → Hit x.m (suspended x+8*k) false)
    (run : XSteps Scrub.reset 0 (enter x) 28 y 11283) {target : Nat}
    (done : finish b y = some (target,out)) : out.m.mem 0x113000 = x.m.mem 0x113000 := by
  obtain ⟨_,_,run',ret,sp,_,_,_,_,_,r⟩ := ServicePilotReset.execute ok.reset h
  obtain ⟨rfl,_⟩ := ret_det ret run run'
  obtain ⟨_,store,_,_,st,_⟩ := ServicePilotReset.enter_stack h
  have room := h.room
  have ptr : (prepared y).r RSP = suspended x := by change y.r RSP+16 = _; omega
  have pop (k : Nat) (hk : k < order.length) :
      Hit (prepared y).m ((prepared y).r RSP+8*k) false := by
    rw [ptr]; exact (st.trans r.stable).hit (hits k hk)
  obtain ⟨_,_,_,mem,_⟩ := Dispatch.Low.pops order (prepared y) (by decide) (by decide) pop
  have eq : (leave (execL (order.map .pop) (prepared y))).2 = out := by
    unfold finish at done
    split at done
    · exact congrArg Prod.snd (Option.some.inj done)
    · cases done
  have leave_mem (v : XSt) : (leave v).2.m.mem = v.m.mem := rfl
  have result : out.m.mem = cleanup y.m.mem :=
    (congrArg (fun v : XSt => v.m.mem) eq.symm).trans ((leave_mem _).trans mem)
  have base : Low.first .a = 0x107000/8 := rfl
  rw [result,cleanup,ite_eq_right (by decide),ite_eq_right (by omega),
    r.frame _ (.inl (by omega)) (by intro i hi; omega),store,X86.upd,ite_eq_right (by omega)]

private theorem terminal {b : ByteArray} (ok : ServicePilotRetirement.Checks b) {src : XSt} {u : St} {gf : Nat → Nat}
    (c : ServicePilotRetirement.Context src)
    (t : ServicePilotExitBridge.Terminal b x u gf) (ptr : suspended x = suspended src)
    (r : ServicePilotRetirement.Returned b q src (ServicePilotExitBridge.atEnd x u gf) z out) :
    out.m.mem 0x113000 = x.m.mem 0x113000 := by
  have sp := t.suspended.trans ptr
  obtain ⟨h,hits⟩ := ServicePilotResetHits.ready t.live t.psc t.cpl t.sp
    (by rw [sp]; exact c.room) (by rw [sp]; exact c.limit) (by rw [sp]; exact c.align)
  obtain ⟨w,run,_,done⟩ := r.reset
  have p := ServicePilotResetHits.preserved t.live t.psc
  exact (reset ok h hits run done).trans ((p.off _ away).trans (t.memory _ away (by decide) (by decide)))

private theorem frame {b : ByteArray} {u : St} {r : ServicePilotFrame.Request} (small : r.count ≤ 256) :
    (ServicePilotFrameMachine.user b x r u).m.mem 0x113000 = x.m.mem 0x113000 := by
  have view (a : Nat) (h : ¬ ServicePilotKeptMasked.Masked a) :
      (ServicePilotFrameMachine.user b x r u).m.mem a = (ServicePilotFrame.build x r).m.mem a :=
    ServicePilotIretReady.view_off h
  exact (view 0x113000 (by decide)).trans (ServicePilotRecordLink.build_frame x r small _ (by decide))

private theorem completed {b : ByteArray} (ok : ServicePilotRetirement.Checks b)
    {u : St} {gf : Nat → Nat} (c : ServicePilotRetirement.Context x)
    (ptr : suspended (ServicePilotGuestDecode.leave z) = suspended x)
    (h : ServicePilotRetirement.Completed b q x z u ram gf out) :
    out.m.mem 0x113000 = (ServicePilotGuestDecode.leave z).m.mem 0x113000 :=
  terminal ok c h.terminal ptr h.returned

/-- Retirement preserves the peer slot even when execution resumed mid-call. -/
theorem at_endpoint {b q x z u mem gf out} (ok : ServicePilotRetirement.Checks b)
    (c : ServicePilotRetirement.Context x) (p : ServicePilotRetirement.Endpoint b q x z)
    (h : ServicePilotRetirement.Completed b q x z u mem gf out) :
    out.m.mem 0x113000 = z.m.mem 0x113000 :=
  completed ok c (p.controller 0x117010 (by decide)) h

private theorem ptr_eq (keep : ∀ a, 0x109000 ≤ a → y.m.mem a = x.m.mem a) :
    suspended y = suspended x := keep 0x117010 (by decide)

private theorem execution {b : ByteArray} (ok : ServicePilotRetirement.Checks b) {scratch u : St} {gf : Nat → Nat}
    (e : Execution b q x scratch ram gf u z out n) : out.m.mem 0x113000 = x.m.mem 0x113000 := by
  have small := Nat.le_trans (Nat.le_of_eq (e.start.prepared.len.symm.trans e.start.entry.len))
    e.start.entry.small
  refine (completed ok e.start.context (ptr_eq e.run.preserved) e.exit).trans
    ((e.run.preserved 0x113000 (by decide)).trans ?_)
  exact (frame (b := b) (x := ServicePilotCallerFrame.before x) (u := u) small).trans
    (e.start.saved.below _ (by decide) (by decide) (by decide))

theorem round {s : Setup} (h : Round ram s x q y n) : y.m.mem 0x113000 = x.m.mem 0x113000 := by
  obtain ⟨u,z,out,k,e,rfl,_⟩ := h
  have p := ServicePilotLoadedRequest.placed x q _ _ s.layout.ret s.layout.dev
    e.start.entry.small s.layout.hi
  have lo := s.layout.lo
  exact (off _ _ (by decide)).trans ((execution pilot_checks e).trans (p.below _ (by omega)))

variable {f : Schedule}

theorem history {i : Nat} {qs : List Request} {rs : List Response}
    (h : History ram f i x qs rs y n) : y.m.mem 0x113000 = x.m.mem 0x113000 := by
  induction h with
  | nil => rfl
  | cons step _ ih => exact ih.trans (round step)

theorem initial {es : List Event} {w mid : XSt} {k l : Nat}
    (p : ServicePilotBootWindow.Prefix ram x f es w mid y k l) :
    (ServicePilotBootWindow.start ram x w).m.mem 0x113000 = 0 :=
  (off _ _ (by decide)).trans p.reset.tokenB

#print axioms at_endpoint
#print axioms round
#print axioms history
#print axioms initial

end FormLang.Architecture.ServicePilotPeerIdle
