import FormLang.Architecture.ServicePlatformShimABI
import FormLang.Architecture.ServicePlatformShimCuts

/-! Delay the first operand read until after the two yields. Never refetch
its four instruction bytes, and never insert a fresh guest between steps. -/
namespace FormLang.Architecture.ServicePlatformShimTrace
open Backend.X64 Backend.X64ShippedAccept BootByteWalk
open Sys.KBootPages (Tenant)
open ServicePlatformShimLive (Live data dataAt postAt)
open ServicePlatformShimLive renaming post → afterCall
open ServicePlatformShimHeader (one oneAt issue_at bounds_at)
open ServicePlatformShimStep (act beginJob finish finishJob Path)
open ServicePlatformShimWarm (user userAt)
open ServicePlatformShimABI (result resultAt)
open ServicePlatformUserTables (Tables)
open ServicePlatformFirstResume (Output)
open ServicePlatformInitBytes (byte)
open ServicePlatformRejoinPaid renaming post → afterFetch

variable {x : XSt} {m : Bytes} {out : Output}

theorem path_at (t : Tenant) (h : Live x m t) :
    act 0x200006 x m (.load 7 0) = some (0x200006,oneAt t x m,dataAt t m) ∧
    Path 0x200006 (oneAt t x m) (dataAt t m) 0x200050 (resultAt t x m) (postAt t m) 11 ∧
    Tables (postAt t m) := by
  obtain ⟨a,l,b⟩ := issue_at t h
  obtain ⟨arg,len,gas⟩ := bounds_at t x m
  obtain ⟨g,c⟩ := ServicePlatformShimGuards.guards_at t b arg len gas
  obtain ⟨s,tables⟩ := ServicePlatformShimCall.call_at t c
  exact ⟨a,(l.append g).append s,tables⟩

theorem path (h : Live x m) :
    act 0x200006 x m (.load 7 0) = some (0x200006,one x m,data m) ∧
    Path 0x200006 (one x m) (data m) 0x200050 (result x m) (afterCall m) 11 ∧
    Tables (afterCall m) := path_at .a h

structure Trace (out : Output) (m : Bytes) (z : XSt) (t : Tenant := .a) : Prop where
  initial : beginJob t out (.load 7 0) 4 m = some (0x200006,oneAt t (userAt t out m) m,dataAt t m)
  steps : Path 0x200006 (oneAt t (userAt t out m) m) (dataAt t m) 0x200050 z (postAt t m) 11
  tables : Tables (postAt t m)

theorem Trace.finish_at {t z} (h : Trace out m z t) :
    finishJob t out (.load 7 0) 4 m = some (z,postAt t m) := by
  simp only [finishJob,h.initial,Option.bind_eq_bind,Option.bind_some,h.steps.exec,guard,
    ↓reduceIte,pure]

theorem Trace.finish_eq {z} (h : Trace out m z) :
    finish out (.load 7 0) 4 m = some (z,afterCall m) := h.finish_at

theorem trace_at (t : Tenant) (h : Live (userAt t out m) m t) (pc : out.user.rip = 0x200002)
    (cpl : Sys.X86Trap.cpl out.user = 3) (eq : out.cpu.m.cr3 = (userAt t out m).m.cr3) :
    Trace out m (resultAt t (userAt t out m) m) t := by
  obtain ⟨a,l,tables⟩ := path_at t h
  refine ⟨?_,l,tables⟩
  simp only [beginJob,pc,cpl,eq,guard,and_self,↓reduceIte,pure,Option.bind_eq_bind,Option.bind_some]
  exact a

theorem trace (h : Live (user out m) m) (pc : out.user.rip = 0x200002)
    (cpl : Sys.X86Trap.cpl out.user = 3) (eq : out.cpu.m.cr3 = (user out m).m.cr3) :
    Trace out m (result (user out m) m) := trace_at .a h pc cpl eq

theorem execute {ram scratch gf retire B lsr o e w q d v} {p : ServiceRun.Pair staged B lsr}
    (r : ServicePlatformRejoin.Resumed ram x scratch gf retire p o e w q d v out)
    (pages : ServicePlatformShimPages.Pages (afterFetch (byte v))) :
    let m := afterFetch (byte v)
    Trace out m (result (user out m) m) := by
  have h := ServicePlatformShimLive.start r pages
  exact trace h r.returned.pc r.returned.fields.user (r.returned.switched.root.trans h.root.symm)

#print axioms path_at
#print axioms Trace.finish_at
#print axioms trace_at
#print axioms path
#print axioms Trace.finish_eq
#print axioms trace
#print axioms execute
end FormLang.Architecture.ServicePlatformShimTrace
