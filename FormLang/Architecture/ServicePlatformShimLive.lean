import FormLang.Architecture.ServicePlatformShimPages
import FormLang.Architecture.ServicePlatformShimStep
import FormLang.Architecture.ServicePlatformShimFixed
import FormLang.Architecture.ServicePlatformShimMark

namespace FormLang.Architecture.ServicePlatformShimLive
open Backend.X64 Backend.X64ShippedAccept BootByteWalk Sys.KBootPages
open ServicePlatformInitBytes (byte)
open ServicePlatformRejoinPaid renaming post → afterFetch
open ServicePlatformRejoin (Resumed)
open ServicePlatformShimPages (Pages)
open ServicePlatformShimWarm (user)
open ServicePlatformShimStep (step act)
open ServicePlatformFirstData (replace)
open ServicePlatformUserTables (Tables)

/-- Exact memory after one header walk and the CALL, respectively. The
following two reads and instruction windows revisit marked entries. -/
def data (m : Bytes) := ServicePlatformShimData.post m .a
def post (m : Bytes) := ServicePlatformShimStack.post (data m) .a 0x200039

structure Live (x : XSt) (m : Bytes) : Prop where
  tables : Tables m
  fixed : ServicePlatformUserTextWalk.post m .a = m
  text : ServiceLoader.block m 0x200000 80 = Guest.Shim.expected
  pages : Pages m
  root : x.m.cr3 = root .a * 4096
  cpl : x.m.cpl = 3
  pk : x.m.pkru = 0
  ptr : x.r 12 = Placement.dataVA .a
  sp : x.r RSP = 0x205000
  words : x.m.mem = word m

variable {x y : XSt} {m : Bytes}

theorem Live.code (h : Live x m) {pc n : Nat} {op : Guest.Shim.Op}
    (lo : 0x200000 ≤ pc) (hi : pc + 7 ≤ 0x200050)
    (dec : Guest.Shim.fetch Guest.Shim.expected pc = some (op,n)) :
    step pc x m = act (pc+n) x m op := by
  rw [← h.text] at dec
  have read := ServicePlatformShimFetch.fetch_eq .a h.tables h.fixed lo hi dec
  simp only [step,h.cpl,guard,↓reduceIte, pure, Option.bind_eq_bind,Option.bind_some,h.root,read]

theorem Live.regs (h : Live x m) (root : y.m.cr3 = x.m.cr3) (user : y.m.cpl = 3)
    (pk : y.m.pkru = 0) (ptr : y.r 12 = x.r 12) (sp : y.r RSP = x.r RSP)
    (words : y.m.mem = x.m.mem) : Live y m :=
  ⟨h.tables,h.fixed,h.text,h.pages,root.trans h.root,user,pk,ptr.trans h.ptr,
    sp.trans h.sp,words.trans h.words⟩

theorem start {ram scratch gf retire B lsr o e w q d v out} {p : ServiceRun.Pair staged B lsr}
    (r : Resumed ram x scratch gf retire p o e w q d v out)
    (pages : Pages (afterFetch (byte v))) :
    Live (user out (afterFetch (byte v))) (afterFetch (byte v)) := by
  have ready := ServicePlatformShimWarm.start r (m := afterFetch (byte v))
    (fun j hj => pages .a j (by omega))
  have mem : afterFetch (byte v) = ServicePlatformRejoinFetch.post out.ram .a := by
    rw [r.returned.bytes]; rfl
  refine ⟨r.tables,?_,?_,pages,rfl,rfl,rfl,ready.ptr,ready.rsp,rfl⟩
  · rw [mem]
    exact ServicePlatformShimFixed.idem _ .a 0
  · rw [mem,← r.returned.shim]
    unfold ServiceLoader.block
    apply congrArg List.ofFn
    funext i
    simp only [ServicePlatformRejoinFetch.post,ServicePlatformUserTextWalk.text _ _ _
      (Nat.le_add_right 0x200000 i.val)]

#print axioms Live.code
#print axioms start
end FormLang.Architecture.ServicePlatformShimLive
