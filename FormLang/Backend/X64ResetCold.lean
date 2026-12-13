import FormLang.Backend.X64RetirePair
import FormLang.Architecture.BootCacheWalk

/-! A translation-only prefix for either job's reset. Three extra write-mode
requests, not instructions or stores, populate the three needed VPNs. The
model starts with empty TLB and paging-structure caches and does not fill the
latter. No claim that boot or the real caller issues this warmup. -/
namespace FormLang.Backend.X64.Scrub.Low.Cold
open Sys KBootPages Architecture

/-- The only image words required in RAM. Index zero has the same address in
X86's table model and in byte-addressed memory. -/
def Initial (b : ByteArray) (t : Tenant) (m : Nat → Nat) : Prop :=
  ∀ l, l < 3 → m ((root t+l)*4096) = entry b (root t+l) 0

theorem image_initial (b : ByteArray) (t : Tenant) :
    Initial b t (BootCacheWalk.byteImageMem b) := by
  intro l hl
  simpa only [Nat.mul_zero,Nat.add_zero] using
    BootCacheWalk.byteImageMem_realizes b t l (by omega) 0 (by decide)

private structure Path (t : Tenant) (m : Nat → Nat) (hot : Bool) : Prop where
  top : m (root t*4096) = (root t+1)*4096 + (if hot then 39 else 7)
  mid : m ((root t+1)*4096) = (root t+2)*4096 + (if hot then 39 else 7)
  large : m ((root t+2)*4096) = if hot then 227 else 131

private theorem initial_path {b t m} (ok : PairedImage.accept b) (h : Initial b t m) :
    Path t m false := by
  simp only [PairedImage.accept,KBootPages.accept,Bool.and_eq_true] at ok
  have word (l) (hl : l < 3) := (h l hl).trans (checked ok.1.1.1 t l (by omega) 0 (by decide))
  exact ⟨word 0 (by decide),word 1 (by decide),word 2 (by decide)⟩

private def mark (t : Tenant) (m : Nat → Nat) (d : Nat) :=
  X86.upd (X86.upd (X86.upd m (root t*4096) ((root t+1)*4096+39))
    ((root t+1)*4096) ((root t+2)*4096+39)) ((root t+2)*4096) d

private theorem path_walk {t m hot a} (h : Path t m hot) (lo : a < 2^21) :
    X86.walk m (root t*4096) a = (some (leaf t a),3,mark t m (if hot then 227 else 163)) := by
  have i3 : X86.idx a 3 = 0 := by unfold X86.idx; omega
  have i2 : X86.idx a 2 = 0 := by unfold X86.idx; omega
  have i1 : X86.idx a 1 = 0 := by unfold X86.idx; omega
  obtain ⟨r,p,d⟩ := h
  cases t <;> cases hot <;> simp [root] at r p d <;>
    simp [X86.walk,X86.walkL,i3,i2,i1,X86.upd,root,X86.present,X86.nextBase,
      X86.psBit,X86.wBit,X86.uBit,X86.xdBit,X86.gBit,X86.pkOf,leaf,Nat.mod_eq_of_lt lo,
      r,p,d,mark,X86.setA,X86.aBit]

private abbrev Cache := Nat → Nat → Option Nat

private def caller (b : ByteArray) (t : Tenant) (m : Nat → Nat) (c : Cache) : X86.MSt where
  mem := m
  reg := fun i => if i = 7 then entry b (root t+6) 3 / 8
    else if i = 6 then 1024 else if i = RSP then stack t else 0
  cr3 := root t * 4096
  tlb := c
  btb := fun _ => none
  specCtrl := 0

private def fill (t : Tenant) (c : Cache) (a : Nat) : Cache := fun q v =>
  if q = 0 ∧ v = X86.vpn a then some (X86.enc (leaf t a) true) else c q v

private theorem request {t m hot c a} (b : ByteArray) (h : Path t m hot)
    (lo : a < 2^21) (fresh : X86.look c 0 (X86.vpn a) = none) :
    X86.xlate (caller b t m c) a true = (some a,fill t c a,3,mark t m 227) := by
  have pc : X86.pcid (caller b t m c) = 0 := Nat.mul_mod_left _ _
  have w : X86.walkFrom (caller b t m c) a = X86.walk m (root t*4096) a := by
    change X86.walk m (root t * 4096 / 4096 * 4096) a = _
    rw [Nat.mul_div_cancel _ (by decide)]
  have eq : (leaf t a).frame + a % 4096 = a := by simp [leaf]; omega
  have miss : X86.hitOk (caller b t m c) a true = false := by
    simp only [X86.hitOk,pc,show (caller b t m c).tlb = c from rfl,fresh]
  simp only [X86.xlate,ite_eq_right (show ¬ X86.KBASE ≤ a by unfold X86.KBASE; omega),
    miss,Bool.false_eq_true,ite_false,X86.xmiss,w,path_walk h lo,eq,
    show X86.allowed (caller b t m c) true (leaf t a).w (leaf t a).u (leaf t a).pk = true from rfl,
    ite_true,Bool.true_or,pc]
  have overwrite (f : Nat → Nat) (p x y : Nat) : X86.upd (X86.upd f p x) p y = X86.upd f p y := by
    funext i; by_cases e : i = p <;> simp [X86.upd,e]
  have last (d) : mark t m d (leaf t a).addr = d := ite_eq_left rfl
  rw [last,show (leaf t a).addr = (root t+2)*4096 from rfl,mark,overwrite]
  cases hot <;> rfl

/-- Caller registers and privilege are supplied, not derived from a CALL. -/
def start (b : ByteArray) (t : Tenant) (m : Nat → Nat) := caller b t m (fun _ _ => none)

def addresses (t : Tenant) := [stack t - 8, (root t+4)*4096, (root t+5)*4096]

/-- Every request translates to itself with exactly three walk reads. Thread
both outputs of `xlate` (TLB and memory) to the next request. -/
inductive Prefix : X86.MSt → List Nat → X86.MSt → Prop where
  | nil {s} : Prefix s [] s
  | cons {s a c m as y} (step : X86.xlate s a true = (some a,c,3,m))
      (tail : Prefix { s with tlb := c, mem := m } as y) : Prefix s (a::as) y

private def Fresh (t : Tenant) : Cache → List Nat → Prop
  | _, [] => True
  | c, a::as => a < 2^21 ∧ X86.look c 0 (X86.vpn a) = none ∧ Fresh t (fill t c a) as

private theorem warmed {t m hot c} (b : ByteArray) (as : List Nat) (h : Path t m hot)
    (fresh : Fresh t c as) (nonempty : as ≠ []) :
    ∃ n, Prefix (caller b t m c) as (caller b t n (as.foldl (fill t) c)) ∧ Path t n true ∧
      ∀ i, i < root t*4096 ∨ (root t+2)*4096 < i → n i = m i := by
  induction as generalizing m hot c with
  | nil => contradiction
  | cons a as ih =>
    obtain ⟨lo,miss,rest⟩ := fresh
    have step := request b h lo miss
    have ready : Path t (mark t m 227) true := by cases t <;> exact ⟨rfl,rfl,rfl⟩
    have frame (i) (hi : i < root t*4096 ∨ (root t+2)*4096 < i) : mark t m 227 i = m i := by
      unfold mark X86.upd
      rw [ite_eq_right,ite_eq_right,ite_eq_right] <;> omega
    by_cases done : as = []
    · subst as; exact ⟨_,.cons step .nil,ready,frame⟩
    obtain ⟨n,run,path,keep⟩ := ih ready rest done
    exact ⟨n,.cons step run,path,fun i hi => (keep i hi).trans (frame i hi)⟩

private theorem covers (t : Tenant) {a : Nat} (ha : used t a) :
    X86.look ((addresses t).foldl (fill t) (fun _ _ => none)) 0 (X86.vpn a) =
      some (X86.enc (leaf t a) true) := by
  have pages : X86.vpn a = root t+4 ∨ X86.vpn a = root t+5 ∨ X86.vpn a = root t+9 := by
    unfold X86.vpn; simp [used,privateByte,stack] at ha; omega
  have eq : leaf t a = leaf t (X86.vpn a * 4096) := by simp [leaf,X86.vpn]
  rw [eq]
  rcases pages with p|p|p <;> rw [p] <;> cases t <;> rfl

private theorem fresh_pages (t : Tenant) : Fresh t (fun _ _ => none) (addresses t) := by
  cases t <;> simp only [addresses,Fresh] <;> decide +kernel

private theorem ready {b t n} (ok : PairedImage.accept b) (layout : Placement.layout b t)
    (path : Path t n true) :
    Prepared b t { m := caller b t n ((addresses t).foldl (fill t) (fun _ _ => none)) } := by
  let x : XSt := { m := caller b t n ((addresses t).foldl (fill t) (fun _ _ => none)) }
  have tables : Tables t x := ⟨rfl,path.top,path.mid,path.large⟩
  refine ⟨layout,(linked ok t x).2.mpr tables,rfl,?_,rfl,rfl,rfl⟩
  intro a ha
  change X86.look _ (root t * 4096 % 4096) _ = _
  rw [Nat.mul_mod_left]
  exact covers t ha

/-- From the three unmarked image words, for either choice of tenant, obtain
an actual Prepared entry. Both jobs' private bytes retain their input values. -/
theorem prepared {b t m} (ok : PairedImage.accept b) (layout : Placement.layout b t)
    (init : Initial b t m) :
    (start b t m).cr3 = jobCR3 b t ∧
    ∃ x, Prefix (start b t m) (addresses t) x.m ∧ Prepared b t x ∧
      ∀ j i, privateByte j i → byte x i = Isa.getB (m (cell i)) (i%8) 1 := by
  obtain ⟨n,run,path,keep⟩ := warmed b (addresses t) (initial_path ok init) (fresh_pages t) (by simp [addresses])
  let x : XSt := { m := caller b t n ((addresses t).foldl (fill t) (fun _ _ => none)) }
  have p := ready ok layout path
  refine ⟨p.path.1,x,run,p,?_⟩
  intro j i hi
  have sep : cell i < root t*4096 ∨ (root t+2)*4096 < cell i := by
    cases j <;> cases t <;> simp [privateByte,root,cell] at hi ⊢ <;> omega
  exact congrArg (fun w => Isa.getB w (i%8) 1) (keep _ sep)

end FormLang.Backend.X64.Scrub.Low.Cold
