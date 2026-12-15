import FormLang.Architecture.ServicePlatformShimABI
import FormLang.Architecture.ServicePlatformShimCuts

/-! Delay the first operand read until after the two yields. Never refetch
its four instruction bytes, and never insert a fresh guest between steps. -/
namespace FormLang.Architecture.ServicePlatformShimTrace
open Backend.X64 Backend.X64ShippedAccept BootByteWalk
open ServicePlatformShimLive (Live data)
open ServicePlatformShimLive renaming post → afterCall
open ServicePlatformShimHeader (one issue bounds)
open ServicePlatformShimStep (act beginAt finish Path)
open ServicePlatformShimWarm (user)
open ServicePlatformShimABI (result)
open ServicePlatformUserTables (Tables)
open ServicePlatformFirstResume (Output)
open ServicePlatformInitBytes (byte)
open ServicePlatformRejoinPaid renaming post → afterFetch

variable {x : XSt} {m : Bytes} {out : Output}

theorem path (h : Live x m) :
    act 0x200006 x m (.load 7 0) = some (0x200006,one x m,data m) ∧
    Path 0x200006 (one x m) (data m) 0x200050 (result x m) (afterCall m) 11 ∧
    Tables (afterCall m) := by
  obtain ⟨a,l,b⟩ := issue h
  obtain ⟨arg,len,gas⟩ := bounds x m
  obtain ⟨g,c⟩ := ServicePlatformShimGuards.guards b arg len gas
  obtain ⟨s,t⟩ := ServicePlatformShimCall.call c
  exact ⟨a,(l.append g).append s,t⟩

structure Trace (out : Output) (m : Bytes) (z : XSt) : Prop where
  initial : beginAt out (.load 7 0) 4 m = some (0x200006,one (user out m) m,data m)
  steps : Path 0x200006 (one (user out m) m) (data m) 0x200050 z (afterCall m) 11
  tables : Tables (afterCall m)

theorem Trace.finish_eq {z} (h : Trace out m z) :
    finish out (.load 7 0) 4 m = some (z,afterCall m) := by
  simp only [finish,h.initial,Option.bind_eq_bind,Option.bind_some,h.steps.exec,guard,
    ↓reduceIte,pure]

theorem trace (h : Live (user out m) m) (pc : out.user.rip = 0x200002)
    (cpl : Sys.X86Trap.cpl out.user = 3) (eq : out.cpu.m.cr3 = (user out m).m.cr3) :
    Trace out m (result (user out m) m) := by
  obtain ⟨a,l,t⟩ := path h
  refine ⟨?_,l,t⟩
  simp only [beginAt,pc,cpl,eq,guard,and_self,↓reduceIte,pure,Option.bind_eq_bind,Option.bind_some]
  exact a

theorem execute {ram scratch gf retire B lsr o e w q d v} {p : ServiceRun.Pair staged B lsr}
    (r : ServicePlatformRejoin.Resumed ram x scratch gf retire p o e w q d v out)
    (pages : ServicePlatformShimPages.Pages (afterFetch (byte v))) :
    let m := afterFetch (byte v)
    Trace out m (result (user out m) m) := by
  have h := ServicePlatformShimLive.start r pages
  exact trace h r.returned.pc r.returned.fields.user (r.returned.switched.root.trans h.root.symm)

#print axioms path
#print axioms Trace.finish_eq
#print axioms trace
#print axioms execute
end FormLang.Architecture.ServicePlatformShimTrace
