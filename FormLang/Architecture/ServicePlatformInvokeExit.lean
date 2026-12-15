import FormLang.Architecture.ServicePlatformInvokePost
import FormLang.Architecture.ServicePlatformInvokeExitFetch
import FormLang.Architecture.ServicePlatformInvokeRegs

/-! Two ordered stores decoded and translated from either returned state. The
last instruction is decoded, not delivered. The resulting PC is the saved
continuation if delivery succeeds. The first store can change the leaf D
bit, so the second fetch uses a fresh text and walk invariant. -/
namespace FormLang.Architecture.ServicePlatformInvokeExit
open Backend.X64 Sys.KBootPages
open BootByteWalk (Bytes word)
open ServicePlatformInvokeStep (Result Live)
open ServicePlatformInvokeExitFetch (fetch sites_at)
open ServicePlatformInvokePost (putAt postAt)
open ServicePlatformInvokeExitData (leaf)
open ServicePlatformShimReturn (answer)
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

structure Ready (x : XSt) (m : Bytes) (t : Tenant := .a) : Prop where
  tables : ServicePlatformUserTables.Tables m
  marks : ServicePlatformInvokeMarks.Marked m t
  text : ServicePlatformInvokeText.Text m
  root : x.m.cr3 = root t * 4096
  cpl : x.m.cpl = 3
  pk : x.m.pkru = 0
  ptr : x.r 12 = Placement.dataVA t

variable {x : XSt} {m : Bytes}

private theorem Ready.after {t : Tenant} (h : Ready x m t) (src d : Nat) (small : d ≤ 8) :
    Ready (Guest.Exit.store x src d) (putAt t m d (x.r src)) t := by
  obtain ⟨cr,user,pk,regs⟩ := control x src d
  have data : Sys.KBootPages.root t * 4096 + 16384 ≤ Placement.dataPA t + d := by
    unfold Placement.dataPA; omega
  have low : Placement.dataPA t ≤ 0x111000 := by cases t <;> decide
  have high : leaf t ≤ 0x110010 := by cases t <;> decide
  refine ⟨(ServicePlatformInvokeExitData.tables_at t h.tables).write _ _ ?_,
    (ServicePlatformInvokeExitData.marked_at t h.marks).put_at _ _ data, ?_, cr.trans h.root,
    user.trans h.cpl, pk.trans h.pk, (regs 12).trans h.ptr⟩
  · cases t <;> simp only [Placement.dataPA,Sys.KBootPages.root] <;> omega
  · intro a lo hi
    rw [putAt, ServicePlatformFirstWrites.off _ _ _ _ (.inr (by omega)),
      ServicePlatformInvokeExitData.off_at t _ a (by omega), h.text a lo hi]

/-- The two instruction cuts are explicit. In particular the first
store alone does not establish a completed result. -/
structure Ordered (x : XSt) (m : Bytes) (t : Tenant := .a) : Prop where
  first : store 0x200039 x m = some (0x20003d,Guest.Exit.store x 0 0,putAt t m 0 1)
  second : store 0x20003d (Guest.Exit.store x 0 0) (putAt t m 0 1) =
    some (0x200042,Guest.Exit.publish x,postAt t m)
  next : fetch 0x200042 (Guest.Exit.publish x) (postAt t m) = some (.interrupt 129,2,postAt t m)
  ready : Ready (Guest.Exit.publish x) (postAt t m) t

theorem ordered_at (t : Tenant) (h : Live x m t) (ptr : x.r 12 = Placement.dataVA t)
    (ok : x.r 0 = 1) (val : x.r 2 = answer t) : Ordered x m t := by
  have a : Ready x m t := ⟨h.tables,h.marks,h.text,h.root,h.cpl,h.pk,ptr⟩
  have b := a.after 0 0 (by decide)
  rw [ok] at b
  have reg := ((control x 0 0).2.2.2 2).trans val
  have c := b.after 2 8 (by decide)
  rw [reg] at c
  refine ⟨?_,?_,(sites_at t c.root c.cpl c.tables c.marks c.text).2.2,c⟩
  · rw [store,(sites_at t h.root h.cpl h.tables h.marks h.text).1]
    have w := ServicePlatformInvokeExitData.write_at t h.root h.cpl h.pk h.tables h.marks 0 1
      (by decide) (by decide)
    simp only [Option.bind_eq_bind,Option.bind_some,ptr,ok,w]
    rfl
  · rw [store,(sites_at t b.root b.cpl b.tables b.marks b.text).2.1]
    have w := ServicePlatformInvokeExitData.write_at t b.root b.cpl b.pk b.tables b.marks 8 (answer t)
      (by decide) (by decide)
    simp only [Option.bind_eq_bind,Option.bind_some,b.ptr,reg,w]
    rfl

theorem Ordered.finish_eq {t : Tenant} (h : Ordered x m t) : finish 0x200039 x m =
    some (0x200044,Guest.Exit.publish x,postAt t m) := by
  simp only [finish,h.first,Option.bind_eq_bind,Option.bind_some,h.second,h.next]
  rfl

/-- Agreement with the register-machine result excludes the one
potentially dirtied PTE. The payload bytes are the actual store outputs. -/
theorem agree_at (t : Tenant) (h : Live x m t) (wr : Guest.Exit.Writable t x.m)
    (ptr : x.r 12 = Placement.dataVA t) (ok : x.r 0 = 1) (val : x.r 2 = answer t)
    (a : Nat) (al : a%8 = 0) (ne : a ≠ leaf t) :
    word (postAt t m) a = (Guest.Exit.publish x).m.mem a := by
  obtain ⟨one,two,other⟩ := Guest.Exit.output wr ptr
  by_cases first : a = Placement.dataPA t
  · subst a; exact (ServicePlatformInvokePost.words_at t m).1.trans (one.trans ok).symm
  by_cases second : a = Placement.dataPA t+8
  · subst a; exact (ServicePlatformInvokePost.words_at t m).2.trans (two.trans val).symm
  rw [ServicePlatformInvokePost.kept_at t m a al ne first second,h.words a al,other a first second]

theorem ordered (h : Live x m) (ptr : x.r 12 = Placement.dataVA .a)
    (ok : x.r 0 = 1) (val : x.r 2 = 42) : Ordered x m :=
  ordered_at .a h ptr ok val

theorem agree (h : Live x m) (wr : Guest.Exit.Writable .a x.m)
    (ptr : x.r 12 = Placement.dataVA .a) (ok : x.r 0 = 1) (val : x.r 2 = 42)
    (a : Nat) (al : a%8 = 0) (ne : a ≠ 0x106008) :
    word (afterStores m) a = (Guest.Exit.publish x).m.mem a :=
  agree_at .a h wr ptr ok val a al ne

#print axioms ordered_at
#print axioms agree_at
#print axioms ordered
#print axioms Ordered.finish_eq
#print axioms agree
end FormLang.Architecture.ServicePlatformInvokeExit
