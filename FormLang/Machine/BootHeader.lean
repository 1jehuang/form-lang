import FormLang.Machine.Kernel

namespace FormLang.Machine.BootHeader
open Proc

private theorem splitByte {x y : UInt8} {u v : Nat}
    (h : x.toNat + 256*u = y.toNat + 256*v) : x = y ∧ u = v := by
  have hx := x.toNat_lt
  have hy := y.toNat_lt
  constructor
  · apply UInt8.toNat_inj.mp
    omega
  · omega

private def octet (f : File) (n : Nat) := f[n]?.getD 0

private theorem wordByte {f g : File} {n q : Nat} (h : BootElf.word f n = BootElf.word g n)
    (lo : n ≤ q) (hi : q < n+4) (hf : q < f.size) (hg : q < g.size) : f[q]? = g[q]? := by
  let pack (a : File) := (octet a n).toNat + 256*(octet a (n+1)).toNat +
    65536*((octet a (n+2)).toNat + 256*(octet a (n+3)).toNat)
  let tail (a : File) := (octet a (n+1)).toNat + 256*((octet a (n+2)).toNat + 256*(octet a (n+3)).toNat)
  change pack f = pack g at h
  have e : (octet f n).toNat + 256*tail f = (octet g n).toNat + 256*tail g := by
    unfold pack at h
    unfold tail
    omega
  obtain ⟨a,t⟩ := splitByte e
  obtain ⟨b,u⟩ := splitByte t
  obtain ⟨c,v⟩ := splitByte u
  have d := UInt8.toNat_inj.mp v
  have eq : octet f q = octet g q := by
    rcases show q = n ∨ q = n+1 ∨ q = n+2 ∨ q = n+3 by omega with rfl|rfl|rfl|rfl
    · exact a
    · exact b
    · exact c
    · exact d
  simp only [octet, Array.getElem?_eq_getElem hf, Array.getElem?_eq_getElem hg,
    Option.getD_some, Option.some.injEq] at eq ⊢
  exact eq

private theorem header {f g : File} (a : BootElf.accept f = true) (b : BootElf.accept g = true)
    {q : Nat} (lo : 4096 ≤ q) (hi : q < 4108) : f[q]? = g[q]? := by
  have sf := (BootElf.checked a).2.2.2.2.2.2.1
  have sg := (BootElf.checked b).2.2.2.2.2.2.1
  have hf : q < f.size := by omega
  have hg : q < g.size := by omega
  have x := (of_decide_eq_true (BootElf.checked a).1).2.2.2.2.2.2.2.2.2.2.2
  have y := (of_decide_eq_true (BootElf.checked b).1).2.2.2.2.2.2.2.2.2.2.2
  by_cases h : q < 4100
  · exact wordByte (x.1.trans y.1.symm) lo h hf hg
  by_cases z : q < 4104
  · exact wordByte (x.2.1.trans y.2.1.symm) (by omega) z hf hg
  exact wordByte (x.2.2.trans y.2.2.symm) (by omega) hi hf hg

private theorem matched {f bs : File} {va i : Nat} (h : BootTables.matchesAt f va bs = true)
    (lt : i < bs.size) : f[BootTables.index va + i]? = bs[i]? := by
  unfold BootTables.matchesAt at h
  have e := eq_of_beq h
  have sz := congrArg Array.size e
  rw [Array.size_extract] at sz
  have r := congrArg (fun a : File => a[i]?) e
  rw [Array.getElem?_extract, ite_eq_left (by rw [sz]; exact lt)] at r
  exact r

theorem same {i j : Inputs} {f g : File} {k l : Kernel.Image}
    (a : Kernel.Certified i f k) (b : Kernel.Certified j g l)
    {p : Nat} (lo : 0x100000 ≤ p) (hi : p < 0x1001af) :
    f[p - 0xff000]? = g[p - 0xff000]? := by
  by_cases h : p < 0x10000c
  · exact header a.elf b.elf (by omega) (by omega)
  by_cases t : p < 0x100125
  · have lt : p - 0x10000c < BootEntryCode.code.length := by
      have := BootEntryCode.span.2
      omega
    have m := List.mem_range.mpr lt
    rw [show p - 0xff000 = 4096 + (12 + (p - 0x10000c)) by omega]
    exact (eq_of_beq (List.all_eq_true.mp (Bool.and_eq_true_iff.mp a.init).2 _ m)).trans
      (eq_of_beq (List.all_eq_true.mp (Bool.and_eq_true_iff.mp b.init).2 _ m)).symm
  have x := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (BootLong.setup a.long).1).1).1
  have y := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (BootLong.setup b.long).1).1).1
  have lt : p - 0x100125 < 138 := by omega
  rw [show p - 0xff000 = BootTables.index 0x100125 + (p - 0x100125) by
    change p - 0xff000 = 4389 + _
    omega]
  exact (matched x lt).trans (matched y lt).symm

end FormLang.Machine.BootHeader
