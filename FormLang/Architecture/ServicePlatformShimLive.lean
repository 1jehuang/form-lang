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
def dataAt (t : Tenant) (m : Bytes) := ServicePlatformShimData.post m t
def postAt (t : Tenant) (m : Bytes) := ServicePlatformShimStack.post (dataAt t m) t 0x200039

def data (m : Bytes) := ServicePlatformShimData.post m .a
def post (m : Bytes) := ServicePlatformShimStack.post (data m) .a 0x200039

def Request (t : Tenant) (m : Bytes) : Prop := ∀ j, j < 512 →
  word m (Placement.dataPA t + 8*j) = entry staged (root t + 4) j

/-- A must preserve both requests. B needs only its own. -/
def Requests (t : Tenant) (m : Bytes) : Prop := ∀ u, (t = .a ∨ u = t) → Request u m

theorem Requests.own {t m} (h : Requests t m) : Request t m := h t (.inr rfl)

theorem Requests.keep {t m n} (h : Requests t m)
    (same : ∀ u a, (t = .a ∨ u = t) → Placement.dataPA u ≤ a →
      a < Placement.dataPA u + 4096 → n a = m a) : Requests t n := by
  intro u hu j hj
  refine Eq.trans (ServicePlatformYieldState.agree ?_) (h u hu j hj)
  intro a lo hi
  exact same u a hu (by omega) (by omega)

structure Live (x : XSt) (m : Bytes) (t : Tenant := .a) : Prop where
  tables : Tables m
  fixed : ServicePlatformUserTextWalk.post m t = m
  text : ServiceLoader.block m 0x200000 80 = Guest.Shim.expected
  pages : Requests t m
  root : x.m.cr3 = root t * 4096
  cpl : x.m.cpl = 3
  pk : x.m.pkru = 0
  ptr : x.r 12 = Placement.dataVA t
  sp : x.r RSP = 0x205000
  words : x.m.mem = word m

variable {x y : XSt} {m : Bytes}

theorem Live.both (h : Live x m) : Pages m := fun u => h.pages u (.inl rfl)

theorem Live.code {t : Tenant} (h : Live x m t) {pc n : Nat} {op : Guest.Shim.Op}
    (lo : 0x200000 ≤ pc) (hi : pc + 7 ≤ 0x200050)
    (dec : Guest.Shim.fetch Guest.Shim.expected pc = some (op,n)) :
    step pc x m = act (pc+n) x m op := by
  rw [← h.text] at dec
  have read := ServicePlatformShimFetch.fetch_eq t h.tables h.fixed lo hi dec
  simp only [step,h.cpl,guard,↓reduceIte, pure, Option.bind_eq_bind,Option.bind_some,h.root,read]

theorem Live.regs {t : Tenant} (h : Live x m t) (root : y.m.cr3 = x.m.cr3) (user : y.m.cpl = 3)
    (pk : y.m.pkru = 0) (ptr : y.r 12 = x.r 12) (sp : y.r RSP = x.r RSP)
    (words : y.m.mem = x.m.mem) : Live y m t :=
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
  refine ⟨r.tables,?_,?_,fun u _ => pages u,rfl,rfl,rfl,ready.ptr,ready.rsp,rfl⟩
  · rw [mem]
    exact ServicePlatformShimFixed.idem _ .a 0
  · rw [mem,← r.returned.shim]
    unfold ServiceLoader.block
    apply congrArg List.ofFn
    funext i
    simp only [ServicePlatformRejoinFetch.post,ServicePlatformUserTextWalk.text _ _ _
      (Nat.le_add_right 0x200000 i.val)]

#print axioms Requests.own
#print axioms Requests.keep
#print axioms Live.both
#print axioms Live.regs
#print axioms Live.code
#print axioms start
end FormLang.Architecture.ServicePlatformShimLive
