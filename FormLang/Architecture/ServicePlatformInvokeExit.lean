import FormLang.Architecture.ServicePlatformInvokePost
import FormLang.Architecture.ServicePlatformInvokeExitFetch
import FormLang.Architecture.ServicePlatformInvokeRegs

/-! Two ordered stores decoded and translated from A's returned state. The
last instruction is decoded, not delivered. The resulting PC is the saved
continuation if delivery succeeds. The first store can change the leaf D
bit, so the second fetch uses a fresh text and walk invariant. -/
namespace FormLang.Architecture.ServicePlatformInvokeExit
open Backend.X64 Sys.KBootPages
open BootByteWalk (Bytes word)
open ServicePlatformInvokeStep (Result Live)
open ServicePlatformInvokeExitFetch (fetch sites)
open ServicePlatformInvokePost (put)
open ServicePlatformInvokePost renaming post → afterStores
open ServicePlatformInvokeRegs (control)

def store (pc : Nat) (x : XSt) (m : Bytes) : Option Result := do
  let (.store src d,n,b) ← fetch pc x m | none
  let c ← ServicePlatformShimStack.push x.m (x.r 12+d) (x.r src) b
  return (pc+n,Guest.Exit.store x src d,c)

def finish (pc : Nat) (x : XSt) (m : Bytes) : Option Result := do
  let (q,y,b) ← store pc x m
  let (r,z,c) ← store q y b
  let (.interrupt 129,n,d) ← fetch r z c | none
  return (r+n,z,d)

structure Ready (x : XSt) (m : Bytes) : Prop where
  tables : ServicePlatformUserTables.Tables m
  marks : ServicePlatformInvokeMarks.Marked m
  text : ServicePlatformInvokeText.Text m
  root : x.m.cr3 = root .a * 4096
  cpl : x.m.cpl = 3
  pk : x.m.pkru = 0
  ptr : x.r 12 = Placement.dataVA .a

variable {x : XSt} {m : Bytes}

private theorem Ready.after (h : Ready x m) (src d : Nat) (small : d ≤ 8) :
    Ready (Guest.Exit.store x src d) (put m d (x.r src)) := by
  obtain ⟨cr,user,pk,regs⟩ := control x src d
  have base : Placement.dataPA .a = 0x107000 := rfl
  have bound : 0x107000 ≤ Placement.dataPA .a + d ∧ Placement.dataPA .a + d + 8 ≤ 0x10d000 :=
    by omega
  refine ⟨(ServicePlatformInvokeExitData.tables h.tables).write _ _ (.inr (.inl bound)),
    (ServicePlatformInvokeExitData.marked h.marks).put _ _ bound.1, ?_, cr.trans h.root,
    user.trans h.cpl, pk.trans h.pk, (regs 12).trans h.ptr⟩
  intro a lo hi
  rw [put, ServicePlatformFirstWrites.off _ _ _ _ (.inr (by omega)),
    ServicePlatformInvokeExitData.off _ a (by omega), h.text a lo hi]

/-- The two instruction cuts are explicit. In particular the first
store alone does not establish a completed result. -/
structure Ordered (x : XSt) (m : Bytes) : Prop where
  first : store 0x200039 x m = some (0x20003d,Guest.Exit.store x 0 0,put m 0 1)
  second : store 0x20003d (Guest.Exit.store x 0 0) (put m 0 1) =
    some (0x200042,Guest.Exit.publish x,afterStores m)
  next : fetch 0x200042 (Guest.Exit.publish x) (afterStores m) = some (.interrupt 129,2,afterStores m)
  ready : Ready (Guest.Exit.publish x) (afterStores m)

theorem ordered (h : Live x m) (ptr : x.r 12 = Placement.dataVA .a)
    (ok : x.r 0 = 1) (val : x.r 2 = 42) : Ordered x m := by
  have a : Ready x m := ⟨h.tables,h.marks,h.text,h.root,h.cpl,h.pk,ptr⟩
  have b := a.after 0 0 (by decide)
  rw [ok] at b
  have reg := ((control x 0 0).2.2.2 2).trans val
  have c := b.after 2 8 (by decide)
  rw [reg] at c
  refine ⟨?_,?_,(sites c.root c.cpl c.tables c.marks c.text).2.2,c⟩
  · rw [store,(sites h.root h.cpl h.tables h.marks h.text).1]
    have w := ServicePlatformInvokeExitData.write h.root h.cpl h.pk h.tables h.marks 0 1
      (by decide) (by decide)
    simp only [Option.bind_eq_bind,Option.bind_some,ptr,ok,w]
    rfl
  · rw [store,(sites b.root b.cpl b.tables b.marks b.text).2.1]
    have w := ServicePlatformInvokeExitData.write b.root b.cpl b.pk b.tables b.marks 8 42
      (by decide) (by decide)
    simp only [Option.bind_eq_bind,Option.bind_some,b.ptr,reg,w]
    rfl

theorem Ordered.finish_eq (h : Ordered x m) : finish 0x200039 x m =
    some (0x200044,Guest.Exit.publish x,afterStores m) := by
  simp only [finish,h.first,Option.bind_eq_bind,Option.bind_some,h.second,h.next]
  rfl

/-- Agreement with the register-machine result excludes the one
potentially dirtied PTE. The payload bytes are the actual store outputs. -/
theorem agree (h : Live x m) (wr : Guest.Exit.Writable .a x.m)
    (ptr : x.r 12 = Placement.dataVA .a) (ok : x.r 0 = 1) (val : x.r 2 = 42)
    (a : Nat) (al : a%8 = 0) (ne : a ≠ 0x106008) :
    word (afterStores m) a = (Guest.Exit.publish x).m.mem a := by
  obtain ⟨one,two,other⟩ := Guest.Exit.output wr ptr
  by_cases first : a = Placement.dataPA .a
  · subst a; exact (ServicePlatformInvokePost.words m).1.trans (one.trans ok).symm
  by_cases second : a = Placement.dataPA .a+8
  · subst a; exact (ServicePlatformInvokePost.words m).2.trans (two.trans val).symm
  rw [ServicePlatformInvokePost.kept m a al ne first second,h.words a al,other a first second]

#print axioms ordered
#print axioms Ordered.finish_eq
#print axioms agree
end FormLang.Architecture.ServicePlatformInvokeExit
