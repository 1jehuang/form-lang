import FormLang.Architecture.ServiceResidentRingWarm
import FormLang.Architecture.ServiceResidentPagesWalk

/-! Scheduler data mappings from live, byte-addressed table words. `cold` is
an independent translation experiment, not an initial hardware state. -/
namespace FormLang.Architecture.ServiceResidentWitnessElf.Scheduler
open Backend.X64 X86.Ni BootCacheLive Sys.KBootPages
open ServicePilotIretReady (view)

/-- Change only the table layout for the walker, with no cached translations. -/
def cold (x : XSt) : X86.MSt :=
  { (prime x).m with mem := view x.m.mem, tlb := fun _ _ => none }

private theorem tables {x : XSt} (s : ServicePilotFrameMachine.Source resident x) :
    Tables resident (cold x).mem := by
  intro t l hl i hi
  have m : ServicePilotKeptMasked.Masked ((root t + l)*4096 + i) := by
    unfold ServicePilotKeptMasked.Masked; cases t <;> simp only [root] <;> omega
  simp only [cold]
  rw [view, ite_eq_left m, BootCacheWalk.tableWordView_interprets _ t l hl i hi]
  exact s.entries t l hl i hi

private theorem pte {m : Nat → Nat} (h : Tables resident m) (l i : Nat)
    (hl : l < 4) (hi : i < 512) :
    Same (m ((root .a + l)*4096 + i)) (expected .a l i) := by
  have e := h .a l hl i hi
  rw [Sys.KBootPages.checked (ServiceResidentPages.pages resident_pages) .a l hl i hi] at e
  exact e

private def touch (m : Nat → Nat) (a : Nat) := X86.upd m a (X86.setA (m a))
private theorem touched {m : Nat → Nat} (h : Tables resident m) (a : Nat) :
    Tables resident (touch m a) :=
  tables_preserved h (sameMem_upd _ _ _ (same_setA _))

private def bump (r : Option X86.Leaf × Nat × (Nat → Nat)) := (r.1,r.2.1+1,r.2.2)
private theorem descend {m : Nat → Nat} {l base a e next : Nat} (idx : X86.idx a (l+1) = 0)
    (eq : Same (m (base + 0)) e)
    (flags : X86.present e ∧ X86.wBit e ∧ X86.uBit e ∧ X86.xdBit e = false ∧
      X86.psBit e = false ∧ X86.nextBase e = next) :
    X86.walkL a (l+1) base true true false m =
      bump (X86.walkL a l next true true false (touch m (base + 0))) := by
  obtain ⟨pr,w,u,nx,ps,link⟩ := flags
  rw [X86.walkL]
  simp only [idx, same_present eq, same_w eq, same_u eq, same_xd eq, same_ps eq,
    same_nb eq, pr,w,u,nx,ps,link,Bool.false_eq_true,and_false,ite_false,ite_true]
  rfl

def DataPage (a : Nat) := X86.vpn a = 0x11a ∨ X86.vpn a = 0x600

private theorem directory {m : Nat → Nat} (h : Tables resident m) (a : Nat) (page : DataPage a) :
    ∃ n, X86.walkL a 1 ((root .a+2)*4096) true true false m =
      (some (dataLeaf (X86.vpn a)),1,n) := by
  have d := pte h 2 (X86.idx a 1) (by decide) (Nat.mod_lt _ (by decide))
  let e := expected .a 2 (X86.idx a 1)
  have i : X86.idx a 1 = X86.idx (X86.vpn a * 4096) 1 := by
    unfold X86.idx X86.vpn; omega
  have flags : X86.present e ∧ X86.wBit e ∧ X86.uBit e = false ∧ X86.psBit e ∧
      X86.gBit e = false ∧ X86.pkOf e = 0 ∧ X86.xdBit e = decide (0x400 ≤ X86.vpn a) ∧
      e % 2^52 / 2^21 = X86.vpn a / 512 := by
    unfold e
    rw [i]
    rcases page with p | p <;> rw [p] <;> decide
  obtain ⟨pr,w,u,ps,g,pk,nx,frame⟩ := flags
  have big : m ((root .a+2)*4096 + X86.idx a 1) % 2^52 / 2^(12+9*(0+1)) =
      X86.vpn a / 512 := (same_big d 16384).trans frame
  have off : X86.vpn a / 512 * 2^(12+9*(0+1)) + a % 2^(12+9*(0+1)) / 4096 * 4096 =
      X86.vpn a * 4096 := by unfold X86.vpn; omega
  rw [X86.walkL]
  simp only [big, off, same_present d, same_w d, same_u d, same_ps d, same_g d,
    same_pk d, same_xd d, ← show e = expected .a 2 (X86.idx a 1) from rfl,
    pr,w,u,ps,g,pk,nx]
  rw [i]
  exact ⟨_,rfl⟩

theorem coldWalk {x : XSt} (s : ServicePilotFrameMachine.Source resident x)
    (a : Nat) (page : DataPage a) :
    ∃ n, X86.walkFrom (cold x) a = (some (dataLeaf (X86.vpn a)),3,n) := by
  have bound : a < 0x800000 := by unfold DataPage X86.vpn at page; omega
  have i3 : X86.idx a 3 = 0 := by unfold X86.idx; omega
  have i2 : X86.idx a 2 = 0 := by unfold X86.idx; omega
  have t := tables s
  have t' := touched t ((root .a+0)*4096 + 0)
  have t'' := touched t' ((root .a+1)*4096 + 0)
  obtain ⟨n,eq⟩ := directory t'' a page
  refine ⟨n,?_⟩
  have start : X86.start (cold x) a = (3,(root .a+0)*4096,true,true,false) := by
    simp [X86.start, cold, prime, X86.root]
  simp only [X86.walkFrom, start]
  rw [descend (next := (root .a+1)*4096) i3 (pte t 0 0 (by decide) (by decide)) (by decide),
      descend (next := (root .a+2)*4096) i2 (pte t' 1 0 (by decide) (by decide)) (by decide),eq]
  rfl

/-- The byte-addressed PDE is at eight times the within-page word index.
The write experiment commits D to the walk's post-memory, not to `x`. -/
structure Piece (x : XSt) (a : Nat) : Prop where
  pde : (cold x).mem (dataLeaf (X86.vpn a)).addr =
    x.m.mem ((root .a+2)*4096 + 8*X86.idx a 1)
  lookup : X86.look (prime x).m.tlb (X86.pcid (prime x).m) (X86.vpn a) =
    some (X86.enc (dataLeaf (X86.vpn a)) true)
  translation : ∃ n, X86.walkFrom (cold x) a = (some (dataLeaf (X86.vpn a)),3,n) ∧
    ∀ w, let r := X86.xlate (cold x) a w
         let L := dataLeaf (X86.vpn a)
         r.1 = some a ∧ r.2.2.1 = 3 ∧
         r.2.1 0 (X86.vpn a) = some (X86.enc L (w || X86.dBit (n L.addr))) ∧
         r.2.2.2 = if w then X86.upd n L.addr (X86.setD (n L.addr)) else n
  decoded : let f := X86.enc (dataLeaf (X86.vpn a)) true
            X86.fr f + a % 4096 = a ∧ X86.dBit f ∧ X86.wBit f ∧ X86.uBit f = false ∧
            X86.pkOf f = 0 ∧ X86.xdBit f = decide (0x400000 ≤ a)

theorem piece {x : XSt} (s : ServicePilotFrameMachine.Source resident x)
    (a : Nat) (page : DataPage a) : Piece x a := by
  have lo : a < X86.KBASE := by
    change a < 2^47
    unfold DataPage X86.vpn at page; omega
  have frame : X86.vpn a * 4096 + a % 4096 = a := by unfold X86.vpn; omega
  refine ⟨?_, data_lookup x a page, ?_, ?_⟩
  · have i : X86.idx (X86.vpn a * 4096) 1 = X86.idx a 1 := by unfold X86.idx X86.vpn; omega
    have hi : X86.idx a 1 < 512 := Nat.mod_lt _ (by decide)
    have mask : ServicePilotKeptMasked.Masked ((root .a+2)*4096 + X86.idx a 1) := by
      simp only [ServicePilotKeptMasked.Masked, root]; omega
    simp only [cold, dataLeaf, i, view, ite_eq_left mask]
    exact BootCacheWalk.tableWordView_interprets _ .a 2 (by decide) _ hi
  · obtain ⟨n,walk⟩ := coldWalk s a page
    refine ⟨n,walk,?_⟩
    intro w
    have miss : X86.hitOk (cold x) a w = false := by simp [X86.hitOk, X86.look, cold]
    have pc : X86.pcid (cold x) = 0 := by simp [X86.pcid, cold, prime]
    have perm : X86.allowed (cold x) w true false 0 = true := by
      simp [X86.allowed, show (cold x).cpl = 0 from rfl]
    simp [X86.xlate, Nat.not_le.mpr lo, miss, X86.xmiss, walk, dataLeaf, perm, frame, pc]
  · have nx : decide (0x400000 ≤ a) = decide (0x400 ≤ X86.vpn a) := by
      unfold X86.vpn; simp only [decide_eq_decide]; omega
    rw [nx]
    rcases page with p | p <;> rw [p] at frame ⊢ <;> exact ⟨frame,rfl,rfl,rfl,rfl,rfl⟩

structure Mapped (x : XSt) : Prop extends Warm x where
  stackPiece : ∀ a, 0x11af58 ≤ a → a < 0x11af90 → Piece x a
  gpPiece : ∀ a, 0x600000 ≤ a → a < 0x601000 → Piece x a

theorem mapped {x : XSt} (s : ServicePilotFrameMachine.Source resident x) : Mapped x := by
  refine ⟨warm x, ?_, ?_⟩
  · intro a lo hi
    exact piece s a (.inl (by unfold X86.vpn; omega))
  · intro a lo hi
    exact piece s a (.inr (by unfold X86.vpn; omega))

#print axioms mapped
end FormLang.Architecture.ServiceResidentWitnessElf.Scheduler
