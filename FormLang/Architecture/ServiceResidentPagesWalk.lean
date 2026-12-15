import FormLang.Architecture.ServiceResidentPages
import FormLang.Architecture.BootByteData

/-! Live byte walks in either resident address space. All four table pages per
root are checked modulo A/D. The rest of RAM, including the arena contents,
is arbitrary. No claim that stale TLB entries are valid. -/
namespace FormLang.Architecture.ServiceResidentPages
open Sys.KBootPages BootByteWalk BootCacheLive BootCacheWalk X86.Ni

structure Ready (b : ByteArray) (m : Bytes) : Prop where
  image : check b
  tables : Tables b (tableWordView (word m))

variable {b : ByteArray} {m : Bytes}

theorem ready (h : check b) (bytes : ByteRealizes b (word m)) : Ready b m :=
  ⟨h, interpreted_table_view bytes⟩

private theorem modeled {n : Nat → Nat} (h : check b) (viewed : Models m n)
    (tab : Tables b n) : Ready b m := by
  refine ⟨h, ?_⟩
  intro t l hl i hi
  rw [view m _ i hi, ← viewed _ i hi]
  exact tab t l hl i hi

/-- Arbitrary earlier byte reads, writes, faults and flushing tenant switches
in `BootByteData` are allowed before the next walk. -/
theorem scheduled (h : check b) (t : Tenant) (ops : List (Tenant × List Request)) :
    Ready b (ops.foldl (fun z op => slice b op.1 op.2 z) (BootByteWalk.segment b,cold b t)).1 := by
  have r := BootByteWalk.scheduled (checked h).2.1 t ops
  exact modeled h r.model r.ready.live.tables

private theorem Ready.touch (h : Ready b m) (f i : Nat) (hi : i < 512) :
    Ready b (access m (f*4096 + 8*i)) :=
  modeled h.image ((view m).accessed f i hi)
    (tables_preserved h.tables (sameMem_upd _ _ _ (same_setA _)))

private theorem Ready.pte (h : Ready b m) (t : Tenant) (l i : Nat)
    (hl : l < 4) (hi : i < 512) :
    Same (word m ((root t + l)*4096 + 8*i)) (expected t l i) := by
  have eq := h.tables t l hl i hi
  rw [view m _ i hi, Sys.KBootPages.checked (pages h.image) t l hl i hi] at eq
  exact eq

def walk (b : ByteArray) (m : Bytes) (t : Tenant) (v : Nat) :=
  walkBytes v 3 (jobCR3 b t) true true false m

def advance (b : ByteArray) (m : Bytes) (req : Tenant × Nat) : Bytes :=
  (walk b m req.1 req.2).2.2

/-- Accessed bits are committed even on a fault. -/
theorem Ready.after (h : Ready b m) (req : Tenant × Nat) :
    Ready b (advance b m req) := by
  rw [ServiceResidentPages.advance, walk, cr3 h.image]
  exact modeled h.image (walk_corresponds _ _ _ _ _ _ m _ (view m)).post
    (tables_preserved h.tables (walkL_same _ _ _ _ _ _ _))

theorem Ready.history (h : Ready b m) (ops : List (Tenant × Nat)) :
    Ready b (ops.foldl (advance b) m) := by
  induction ops generalizing m with
  | nil => exact h
  | cons op ops ih =>
    rw [List.foldl_cons]
    apply ih
    exact h.after op

/-- The three possible user leaves. The common stack VA has different backing
on the two roots, just as the two data VAs do. -/
inductive Page where | text | data | stack

def Page.index (t : Tenant) : Page → Nat
  | .text => 0 | .data => slot t | .stack => 4

def Page.va (t : Tenant) (p : Page) := 0x200000 + p.index t * 4096

def Page.frame (t : Tenant) : Page → Nat
  | .text => 0x200000 | .data => arena t | .stack => arena t + 4096

def Page.rw : Page → Bool | .text => false | _ => true

def Page.leaf (t : Tenant) (p : Page) : X86.Leaf :=
  ⟨p.frame t, p.rw, true, false, (root t + 3)*4096 + 8*p.index t, p.rw, 0⟩

private def bump (r : Option X86.Leaf × Nat × Bytes) := (r.1,r.2.1+1,r.2.2)

private theorem descend {m : Bytes} {l base v i e next : Nat} (idx : X86.idx v (l+1) = i)
    (eq : Same (word m (base + 8*i)) e)
    (flags : X86.present e ∧ X86.wBit e ∧ X86.uBit e ∧ X86.xdBit e = false ∧
      X86.psBit e = false ∧ X86.nextBase e = next) :
    walkBytes v (l+1) base true true false m =
      bump (walkBytes v l next true true false (access m (base + 8*i))) := by
  obtain ⟨pr,w,u,nx,ps,link⟩ := flags
  rw [walkBytes]
  simp only [idx, same_present eq, same_w eq, same_u eq, same_xd eq, same_ps eq,
    same_nb eq, pr,w,u,nx,ps,link,Bool.false_eq_true,and_false,ite_false,ite_true]
  rfl

private def upper (m : Bytes) (t : Tenant) :=
  access (access m (root t*4096 + 8*0)) ((root t + 1)*4096 + 8*0)

private theorem Ready.two (h : Ready b m) (t : Tenant) : Ready b (upper m t) :=
  (h.touch (root t) 0 (by decide)).touch (root t+1) 0 (by decide)

private theorem toPD (h : Ready b m) (t : Tenant) (v : Nat)
    (i3 : X86.idx v 3 = 0) (i2 : X86.idx v 2 = 0) :
    walk b m t v = bump (bump (walkBytes v 1 ((root t+2)*4096) true true false (upper m t))) := by
  have a := h.pte t 0 0 (by decide) (by decide)
  have c := (h.touch (root t) 0 (by decide)).pte t 1 0 (by decide) (by decide)
  rw [walk, cr3 h.image, descend (base := root t*4096) (next := (root t+1)*4096) i3 a (by cases t <;> decide),
    descend (next := (root t+2)*4096) i2 c (by cases t <;> decide)]
  rfl

private def userTables (m : Bytes) (t : Tenant) :=
  access (upper m t) ((root t+2)*4096 + 8*1)

def userPost (m : Bytes) (t : Tenant) (p : Page) :=
  access (userTables m t) ((root t+3)*4096 + 8*p.index t)

private theorem atPage (h : Ready b m) (t : Tenant) (v : Nat) (p : Page)
    (i3 : X86.idx v 3 = 0) (i2 : X86.idx v 2 = 0) (i1 : X86.idx v 1 = 1)
    (i0 : X86.idx v 0 = p.index t) :
    walk b m t v = (some (p.leaf t),4,userPost m t p) := by
  have d := (h.two t).pte t 2 1 (by decide) (by decide)
  have tab : Ready b (userTables m t) := (h.two t).touch (root t+2) 1 (by decide)
  have e := tab.pte t 3 (p.index t) (by decide) (by cases t <;> cases p <;> decide)
  rw [toPD h t v i3 i2, descend (next := (root t+3)*4096) i1 d (by cases t <;> decide)]
  change bump (bump (bump (walkBytes v 0 ((root t+3)*4096) true true false (userTables m t)))) = _
  rw [walkBytes]
  simp only [i0, same_present e, same_w e, same_u e, same_nb e, same_xd e, same_g e, same_pk e]
  cases t <;> cases p <;> rfl

/-- All 4096 bytes of each page have the stated translation. This includes
A's data at 0x201000, A's stack through 0x204fff, and the two distinct B frames. -/
theorem Ready.mapping (h : Ready b m) (t : Tenant) (p : Page) (i : Nat) (hi : i < 4096) :
    walk b m t (p.va t + i) = (some (p.leaf t),4,userPost m t p) ∧
      (p.leaf t).frame + (p.va t + i) % 4096 = p.frame t + i := by
  have bound : p.index t ≤ 4 := by cases t <;> cases p <;> decide
  refine ⟨atPage h t _ p ?_ ?_ ?_ ?_, ?_⟩
  all_goals simp only [X86.idx, Page.va, Page.leaf] <;> omega

private theorem imageOf (h : Ready b m) (t : Tenant) (v : Nat) (L : X86.Leaf)
    (hit : (walk b m t v).1 = some L) (user : L.u) : LeafImage t v L := by
  let s := project (initial b t) m
  have live : Live b t s := live_of_job (checked h.image).2.1 h.tables rfl
  have psc : PscSound s := pscSound_cold (fun _ _ => rfl)
  have start : X86.start s v = (3, X86.root s, true, true, false) := rfl
  have rootEq := live.activeRoot.trans (cr3 h.image t).symm
  refine user_image (s := s) (view m) live psc v L ?_ user
  simpa only [fromCache, start, rootEq, walk] using hit

/-- Converse to `mapping`. No canonical-address premise is needed: we report
the low 48 address bits used by this four-level walker. In particular the
guard slots and the other tenant's data VA cannot yield a user leaf. -/
theorem Ready.complete (h : Ready b m) (t : Tenant) (v : Nat) (L : X86.Leaf)
    (hit : (walk b m t v).1 = some L) (user : L.u) :
    ∃ p : Page, v % 2^48 = p.va t + v % 4096 ∧ L = p.leaf t ∧
      walk b m t v = (some L,4,userPost m t p) := by
  obtain ⟨a,c,d,_,_,leaf⟩ := imageOf h t v L hit user
  have slot : ∃ p : Page, X86.idx v 0 = p.index t := by
    rcases leaf with e | e | e
    · exact ⟨.text,e.1⟩
    · exact ⟨.data,e.1⟩
    · exact ⟨.stack,e.1⟩
  obtain ⟨p,e⟩ := slot
  have w := atPage h t v p a c d e
  rw [w] at hit
  cases hit
  refine ⟨p, ?_, rfl, w⟩
  simp only [Page.va, X86.idx] at a c d e ⊢
  omega

def permits (s : X86.MSt) (k : Access) (L : X86.Leaf) : Bool :=
  match k with
  | .read => X86.allowed s false L.w L.u L.pk
  | .write => X86.allowed s true L.w L.u L.pk
  | .fetch => X86.fetchAllowed s L.u L.nx

private theorem rights {s : X86.MSt} {k : Access} {L : X86.Leaf}
    (cpl : s.cpl = 3) (nxe : s.nxe) (ok : permits s k L) :
    L.u ∧ (k = .write → L.w) ∧ (k = .fetch → L.nx = false) := by
  cases k <;> simp [permits, X86.allowed, X86.fetchAllowed, cpl, nxe] at ok ⊢
  · exact ok.1
  · exact ⟨ok.1.2, ok.1.1⟩
  · exact ⟨ok.2,ok.1⟩

/-- This time the walk premise is a *byte walker result*, not the static
`KBootPages.Walk` relation. NXE must be enabled for the fetch conclusion. -/
theorem Ready.confined (h : Ready b m) (t : Tenant) (v : Nat) (L : X86.Leaf)
    (s : X86.MSt) (k : Access) (cpl : s.cpl = 3) (nxe : s.nxe)
    (hit : (walk b m t v).1 = some L) (ok : permits s k L) :
    Isolated t k (L.frame + v % 4096) := by
  obtain ⟨user,w,nx⟩ := rights cpl nxe ok
  obtain ⟨p,_,rfl,_⟩ := h.complete t v L hit user
  apply isolated
  cases p with
  | text => exact .inl ⟨Nat.le_add_right _ _, Nat.add_lt_add_left (Nat.mod_lt _ (by decide)) _,
      fun eq => Bool.false_ne_true (w eq)⟩
  | data | stack =>
    refine .inr ⟨?_,fun eq => Bool.false_ne_true (nx eq).symm⟩
    simp only [privateByte, Page.leaf, Page.frame, arena]
    omega

def kernelPost (m : Bytes) (t : Tenant) (v : Nat) :=
  access (upper m t) ((root t+2)*4096 + 8*X86.idx v 1)

/-- The supervisor sees *the same physical arena* via its low writable
identity mapping. The separate 4–8 MiB maps, including GP at 0x600000,
are supervisor writable and NX. The low supervisor alias itself is not NX. -/
theorem Ready.kernel (h : Ready b m) (t : Tenant) (v : Nat)
    (range : v < 0x200000 ∨ 0x400000 ≤ v ∧ v < 0x800000) :
    walk b m t v = (some ⟨v/4096*4096,true,false,false,
      (root t+2)*4096 + 8*X86.idx v 1,decide (0x400000 ≤ v),0⟩,3,kernelPost m t v) := by
  have a : X86.idx v 3 = 0 := by unfold X86.idx; omega
  have c : X86.idx v 2 = 0 := by unfold X86.idx; omega
  have d := (h.two t).pte t 2 (X86.idx v 1) (by decide) (idx_lt _ _)
  let e := expected t 2 (X86.idx v 1)
  have flags : X86.present e ∧ X86.wBit e ∧ X86.uBit e = false ∧ X86.psBit e ∧
      X86.gBit e = false ∧ X86.pkOf e = 0 ∧ X86.xdBit e = decide (0x400000 ≤ v) ∧
      e % 2^52 / 2^21 = v / 2^21 := by
    have i : X86.idx v 1 = v / 2^21 := by unfold X86.idx; omega
    have cases : v / 2^21 = 0 ∨ v / 2^21 = 2 ∨ v / 2^21 = 3 := by omega
    unfold e
    rw [i]
    rcases cases with lo | hi | hi
    · rw [lo, decide_eq_false (by omega : ¬0x400000 ≤ v)]
      cases t <;> decide
    all_goals rw [hi, decide_eq_true (by omega : 0x400000 ≤ v)]; cases t <;> decide
  obtain ⟨pr,rwBit,u,ps,g,pk,nx,frame⟩ := flags
  have big : word (upper m t) ((root t+2)*4096 + 8*X86.idx v 1) % 2^52 / 2^(12+9*(0+1)) =
      v / 2^21 := (same_big d 16384).trans frame
  have offset : v / 2^21 * 2^(12+9*(0+1)) + v % 2^(12+9*(0+1)) / 4096 * 4096 =
      v / 4096 * 4096 := by omega
  rw [toPD h t v a c, walkBytes]
  simp only [big, offset, same_present d, same_w d, same_u d, same_ps d, same_g d,
    same_pk d, same_xd d, ← show e = expected t 2 (X86.idx v 1) from rfl,
    pr,rwBit,u,ps,g,pk,nx]
  rfl

end FormLang.Architecture.ServiceResidentPages
