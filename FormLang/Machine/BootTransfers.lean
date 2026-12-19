import FormLang.Machine.Kernel
import FormLang.Machine.BootRead

namespace FormLang.Machine.BootTransfers
open Proc BootTables
variable {f g : File} {p pc : Nat}

private def branch (op : UInt8) (f : File) (pc : Nat) : Option Int := do
  guard (f[index pc]? == some op)
  return (↑(pc+5) : Int) + signed 4 (← readLE f (pc+1) 4)

private theorem decoded {op : UInt8} {t : Int} (a : branch op f pc = some t) :
    f[index pc]? = some op ∧ ∃ x, readLE f (pc+1) 4 = some x ∧ ↑(pc+5 : Nat) + signed 4 x = t := by
  by_cases h : f[index pc]? = some op <;> cases e : readLE f (pc+1) 4 <;>
    simp [branch,guard,h,e,beq_iff_eq] at a ⊢
  exact a
  contradiction

private theorem transfer {op : UInt8} {t : Int} (a : branch op f pc = some t)
    (b : branch op g pc = some t) (base : 0x100000 ≤ pc) (lo : pc ≤ p)
    (hi : p < pc+5) (top : p < 0x122000) : f[p-0xff000]? = g[p-0xff000]? := by
  obtain ⟨u,x,h,e⟩ := decoded a
  obtain ⟨v,y,j,d⟩ := decoded b
  by_cases same : p = pc
  · subst p
    have eq := u.trans v.symm
    rw [index, ite_eq_left top, show 4096 + (pc-0x100000) = pc-0xff000 by omega] at eq
    exact eq
  have xy := BootRead.signed_eq h j (by omega)
  subst y
  exact BootRead.text h j (by omega) (by omega) (by omega) top

private theorem slice {s t : Nat} {bs : File} (a : f.extract s t = bs)
    (b : g.extract s t = bs) (lo : s ≤ p-0xff000) (hi : p-0xff000 < s+bs.size) :
    f[p-0xff000]? = g[p-0xff000]? := by
  have x := congrArg Array.size a
  have y := congrArg Array.size b
  rw [Array.size_extract] at x y
  have z := congrArg (fun r : File => r[p-0xff000-s]?) (a.trans b.symm)
  simp only [Array.getElem?_extract, Nat.add_sub_of_le lo,x,y,ite_eq_left (show p-0xff000-s < bs.size by omega)] at z
  exact z

private theorem fixedBlock {r d : Nat} {bs : List UInt8}
    (a : TrapReloc.block f r d bs = true) (b : TrapReloc.block g r d bs = true)
    (lo : 0x100000+r ≤ p) (hi : p < 0x100000+r+bs.length)
    (outside : ¬ (0x100000+r+d ≤ p ∧ p < 0x100000+r+d+4)) :
    f[p-0xff000]? = g[p-0xff000]? := by
  let n := p-(0x100000+r)
  have h : n < bs.length := by omega
  have e : ¬ (d ≤ n ∧ n < d+4) := by omega
  rw [show p-0xff000 = 4096+(r+n) by omega]
  exact ((TrapReloc.bytes a n h).2 e).trans ((TrapReloc.bytes b n h).2 e).symm

variable {i j : Inputs} {k l : Kernel.Image}

theorem launch (a : Kernel.Certified i f k) (b : Kernel.Certified j g l)
    (start : k.start = l.start) (layout : k.raw = l.raw) {p : Nat}
    (lo : 0x100203 ≤ p) (hi : p < 0x100220) : f[p-0xff000]? = g[p-0xff000]? := by
  have x := a.long
  have y := b.long
  simp only [BootLong.accept,Bool.and_eq_true,decide_eq_true_eq,matchesAt,beq_iff_eq] at x y
  by_cases u : p < 0x100206
  · exact slice x.1.1.1.2 y.1.1.1.2 (by change 0x1203 ≤ _; omega)
      (by change _ < 0x1206; omega)
  by_cases v : p < 0x10020b
  · have h := x.1.2
    rw [start] at h
    exact transfer (op := 0xe8) (pc := 0x100206) h y.1.2 (by decide) (by omega) v (by omega)
  have m := TrapReloc.checked a.restore
  have n := TrapReloc.checked b.restore
  by_cases w : p < 0x100210
  · exact fixedBlock m.1.1.2 n.1.1.2 (by omega) (by change p < 0x100215; omega) (by omega)
  by_cases z : p < 0x100215
  · have h := m.2
    rw [layout] at h
    exact transfer (op := 0xe9) (pc := 0x100210) h n.2 (by decide) (by omega) z (by omega)
  exact slice (EntryBytes.exactBytes a.headers).2.2.2.1 (EntryBytes.exactBytes b.headers).2.2.2.1
    (by omega) (by change _ < 0x1220; omega)

set_option maxRecDepth 2048 in
theorem handler (a : Kernel.Certified i f k) (b : Kernel.Certified j g l)
    (trap : k.trap = l.trap) {p : Nat} (lo : 0x100430 ≤ p) (hi : p < 0x1005a2) :
    f[p-0xff000]? = g[p-0xff000]? := by
  by_cases u : p < 0x10048d
  · have h : p-0x100430 < TrapStart.signature.length := by have := TrapStart.extent; omega
    rw [show p-0xff000 = 0x1430+(p-0x100430) by omega]
    exact (TrapStart.fetched a.save _ h).trans (TrapStart.fetched b.save _ h).symm
  have m := TrapReloc.checked a.restore
  have n := TrapReloc.checked b.restore
  by_cases v : 0x1004b9 ≤ p ∧ p < 0x1004bd
  · have h := m.1.2
    rw [trap] at h
    exact transfer (op := 0xe8) (pc := 0x1004b8) h n.1.2 (by decide) (by omega) v.2 (by omega)
  exact fixedBlock m.1.1.1 n.1.1.1 (by omega) (by change p < 0x1005a2; exact hi) v

end FormLang.Machine.BootTransfers
