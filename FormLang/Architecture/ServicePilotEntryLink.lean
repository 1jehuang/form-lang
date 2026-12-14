import FormLang.Architecture.ServicePilotEarlyPath
import FormLang.Architecture.ServicePilotDenied

/-!
Links the denied-fault delivery state to the entry premise of the early handler
path. `BootInterrupt.Incoming` (established by `installed` for the state reached
by a denied access) supplies the current pointer, stack position and all
translation hits of `ServicePilotEarlyPath.Pre` except the read hit on the
handler page `0x117000`, which stays an explicit premise.
-/

namespace FormLang.Architecture.ServicePilotEntryLink
open X86 Backend.X64 BootInterrupt BootPair
open FormLang.Architecture.ServicePilotEarlyPath (Pre)

theorem pre_of_incoming {x : XSt} (inc : Incoming x false)
    (vec : Backend.X64.Dispatch.Low.Hit x.m 0x117000 false) : Pre x where
  ptr := inc.active
  check := by
    have a : x.m.mem 0x101128 = token false := inc.active
    rw [inc.sp, a]; decide
  hits := ⟨inc.stackPage, inc.jobs false true, inc.jobs true false, inc.resultPage⟩
  vec := vec

open X86.Ni Sys.KBootPages BootCacheLive Backend.X64.Dispatch BootPair in
open FormLang.Architecture.ServicePilotDenied in
/-- A denied CPL3 access in tenant A, followed by trap installation, reaches the
early handler entry `Pre` and, after the decoded early path, `CallerReady.Entry` with `current = token false`, given the handler page
hit before the access. -/
theorem pre_after_denied {b : ByteArray} {t : Sys.KBootPages.Tenant} {s : XSt}
    (live : Live b t s.m) (psc : PscSound s.m) {op : Insn} {ra : Nat} {wr : Bool}
    (acc : target op = some (ra, wr)) (deny : (xlate s.m (s.m.reg ra) wr).1 = none)
    (ctx : Context s false) (root : s.m.mem (token false+8) = s.m.cr3)
    (peer : s.m.mem (token false+16) = token true) (tr : Trap)
    (vec : Backend.X64.Dispatch.Low.Hit s.m 0x117000 false) :
    Pre (install (access s op) false tr) ∧
      ServicePilotCallerReady.Entry
        (ServicePilotEarlyPath.runOps ServicePilotEarlyPath.path (install (access s op) false tr)) := by
  obtain ⟨_, tl, c3, cp, sm, ac, pk, -, w⟩ := denied_step live psc acc deny
  have st : Backend.X64.Dispatch.Low.Stable s (access s op) := ⟨tl, c3, cp, sm, ac, pk⟩
  have ctx1 : Context (access s op) false :=
    ⟨fun w => st.hit (ctx.stackPage w), fun j w => st.hit (ctx.jobs j w),
     fun w => st.hit (ctx.resultPage w)⟩
  have keep (a) (h : ¬TableByte t a) : (access s op).m.mem a = s.m.mem a :=
    (w a).resolve_right h
  have n8 : ¬TableByte t (token false + 8) := by
    cases t <;> simp [TableByte, token, Sys.KBootPages.root]
  have n16 : ¬TableByte t (token false + 16) := by
    cases t <;> simp [TableByte, token, Sys.KBootPages.root]
  have root1 : (access s op).m.mem (token false+8) = (access s op).m.cr3 := by
    rw [keep _ n8]; exact root.trans c3.symm
  have peer1 : (access s op).m.mem (token false+16) = token true := by
    rw [keep _ n16]; exact peer
  obtain ⟨inc, -, -⟩ := installed ctx1 root1 peer1 tr
  have p := pre_of_incoming inc (by
    have h : Backend.X64.Dispatch.Low.Hit (access s op).m 0x117000 false := st.hit vec
    exact h)
  exact ⟨p, ServicePilotEarlyPath.path_entry p inc.peer⟩

open X86.Ni Sys.KBootPages BootCacheLive Backend.X64.Dispatch BootPair in
open FormLang.Architecture.ServicePilotDenied in
/-- `pre_after_denied` with the handler-page hit discharged: the pre-access
state's TLB is the fill of a read miss on 0x117000 from a `Walkable` state
under tenant A's root (`ServicePilotCallerReady.handler_hit`). -/
theorem pre_after_denied_walked {b : ByteArray} {t : Sys.KBootPages.Tenant} {s : XSt}
    {m0 : X86.MSt} (w0 : ServicePilotCallerReady.Walkable m0)
    (hs : s.m = ServicePilotCallerReady.fill m0 0x117000 false)
    (live : Live b t s.m) (psc : PscSound s.m) {op : Insn} {ra : Nat} {wr : Bool}
    (acc : target op = some (ra, wr)) (deny : (xlate s.m (s.m.reg ra) wr).1 = none)
    (ctx : Context s false) (root : s.m.mem (token false+8) = s.m.cr3)
    (peer : s.m.mem (token false+16) = token true) (tr : Trap) :
    Pre (install (access s op) false tr) ∧
      ServicePilotCallerReady.Entry
        (ServicePilotEarlyPath.runOps ServicePilotEarlyPath.path (install (access s op) false tr)) :=
  pre_after_denied live psc acc deny ctx root peer tr
    (hs ▸ ServicePilotCallerReady.handler_hit w0)

end FormLang.Architecture.ServicePilotEntryLink
