import FormLang.Machine.BootHeader
import FormLang.Machine.BootPorts
import FormLang.Machine.BootVector
import FormLang.Machine.BootTransfers
import FormLang.Machine.BootPrimitives
import FormLang.Machine.FetchSuffix
import FormLang.Machine.RootSymbols

/-! Every prefix byte is bound, including relocation fields, shared raw
tails and unreachable alignment padding. Two independently supplied ELFs
with the same Form inputs and translated text cannot disagree anywhere in
the fixed prefix. We do not assume equal symbols, site boundaries, boot
or trap targets. The result is about admission, not CPU implementation. -/
namespace FormLang.Machine.PrefixClosed
open Proc

private theorem length_eq {l r : Layout} {p q : Pending} {x y : Site}
    (a : Linked l p x) (b : Linked r q y) (eq : p.line = q.line) : x.cost = y.cost := by
  have u := a.2
  have v := b.2
  rw [eq] at u
  cases e : q.line <;> simp only [e] at u v
  case plain => rw [Site.cost, Site.cost, u, v]
  all_goals
    obtain ⟨_,_,h⟩ := u
    obtain ⟨_,_,j⟩ := v
    rw [Site.cost,Site.cost,h,j]
    rfl

private theorem offsets {a b : Code} {x y : Layout} {ps qs : List Pending}
    {xs ys : List Site} {pc : Nat}
    (f : ∀ p, pc ≤ p → a.fetch p = b.fetch p)
    (u : Relocate.List.Forall₂ (Linked x) ps xs) (v : Relocate.List.Forall₂ (Linked y) qs ys)
    (r : ps.map (fun z => (z.owner,z.line)) = qs.map (fun z => (z.owner,z.line)))
    (first : chain a pc xs = true) (second : chain b pc ys = true) :
    ps.map Pending.pc = qs.map Pending.pc := by
  induction u generalizing qs ys pc with
  | nil => cases v <;> simp_all
  | @cons p s ps xs h _ ih =>
    cases v with
    | nil => cases r
    | @cons q t qs ys k tail =>
      obtain ⟨es,vs,us⟩ := chain_cons.mp first
      obtain ⟨et,vt,ut⟩ := chain_cons.mp second
      obtain ⟨hd,tl⟩ := List.cons.inj r
      have same := es.symm.trans et
      have w := FetchSuffix.fall vs vt same (length_eq h k (Prod.mk.inj hd).2)
        (fun z l => f z (by omega))
      have bound := (check_bounds (show check a (lower s.stmt).tail s.pc (lower s.stmt).body =
        some s.fall from vs)).1
      rw [← w] at ut
      have e : p.pc = q.pc := (congrArg Prod.fst (Prod.mk.inj h.1).2).symm.trans
        (same.trans (congrArg Prod.fst (Prod.mk.inj k.1).2))
      rw [List.map_cons,List.map_cons,e,ih (fun z l => f z (by omega)) tail tl us ut]

variable {i : Inputs} {f g : File} {k l : Kernel.Image}

/-- These are the only three degrees of freedom in the whole prefix,
    before checking the addresses against the Form implementation. -/
theorem fixed (a : Kernel.Certified i f k) {j} (b : Kernel.Certified j g l)
    (raw : k.raw = l.raw) (start : k.start = l.start) (trap : k.trap = l.trap)
    {p : Nat} (lo : 0x100000 ≤ p) (hi : p < k.raw.base) :
    f[p - 0xff000]? = g[p - 0xff000]? := by
  by_cases x : p < 0x1001af
  · exact BootHeader.same a b lo x
  by_cases y : p < 0x100203
  · exact BootPorts.same a b (by omega) y
  by_cases z : p < 0x100220
  · exact BootTransfers.launch a b start raw (by omega) z
  by_cases t : p < 0x100430
  · exact BootVector.same a b (by omega) t
  by_cases r : p < 0x1005a2
  · exact BootTransfers.handler a b trap (by omega) r
  exact BootPrimitives.same a b raw (by omega) hi

/-- Equality of the limit and every loaded executable byte in the suffix.
    This refers to the byte projection only; no instruction boundaries. -/
structure Suffix (f g : File) (base : Nat) : Prop where
  size : (text f).limit = (text g).limit
  bytes : ∀ p, base ≤ p → p < (text f).limit → (text f).byte p = (text g).byte p

private theorem Suffix.fetch {base : Nat} (rest : Suffix f g base) :
    ∀ p, base ≤ p → (text f).fetch p = (text g).fetch p :=
  FetchSuffix.fetch (a := text f) (b := text g) (base := base)
    ((show (text f).start = 0x100000 from rfl).trans
      (show 0x100000 = (text g).start from rfl)) rest.size rest.bytes


theorem layout (a : Kernel.Admitted i f k) (b : Kernel.Admitted i g l)
    (rest : Suffix f g k.raw.base) : k.program.rows.map Pending.pc = l.program.rows.map Pending.pc := by
  obtain ⟨xs,px,sx,_⟩ := KernelOrder.sound a.toCertified a.order
  obtain ⟨ys,py,sy,_⟩ := KernelOrder.sound b.toCertified b.order
  rw [px] at py
  cases py
  have eq := RootSymbols.raw a b
  have right := b.translated
  rw [← eq] at right
  exact offsets rest.fetch (Relocate.blocks_ok a.relocate) (Relocate.blocks_ok b.relocate)
    (sx.order.trans sy.order.symm) a.translated right

/-- No alterations to the fixed boot, vector, trap, privilege or primitive
    spans can be compensated by another change *anywhere* in that prefix. -/
theorem unique (a : Kernel.admit i f = .ok k) (b : Kernel.admit i g = .ok l)
    (rest : Suffix f g k.raw.base) {p : Nat} (lo : 0x100000 ≤ p) (hi : p < k.raw.base) :
    f[p - 0xff000]? = g[p - 0xff000]? := by
  have u := Kernel.admitted a
  have v := Kernel.admitted b
  obtain ⟨s,t⟩ := RootSymbols.roots u v (layout u v rest)
  exact fixed u.toCertified v.toCertified (RootSymbols.raw u v) s t lo hi

theorem refused (a : Kernel.admit i f = .ok k) (rest : Suffix f g k.raw.base)
    {p : Nat} (lo : 0x100000 ≤ p) (hi : p < k.raw.base)
    (change : f[p - 0xff000]? ≠ g[p - 0xff000]?) : ∃ e, Kernel.admit i g = .error e := by
  cases res : Kernel.admit i g with
  | error e => exact ⟨e,rfl⟩
  | ok l => exact (change (unique a res rest lo hi)).elim

theorem Suffix.of_file {base : Nat} (start : 0x100000 ≤ base)
    (size : BootElf.textSize f = BootElf.textSize g)
    (same : ∀ p, base ≤ p → p < 0x100000 + BootElf.textSize f →
      f[p - 0xff000]? = g[p - 0xff000]?) : Suffix f g base := by
  constructor
  · simp only [text,codeView,size]
  intro p lo hi
  change p < 0x100000 + BootElf.textSize f at hi
  have e := same p lo hi
  rw [show p - 0xff000 = 4096 + (p - 0x100000) by omega] at e
  simp only [text,codeView,←size,e]

end FormLang.Machine.PrefixClosed
