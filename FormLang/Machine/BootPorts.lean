import FormLang.Machine.Kernel
import FormLang.Machine.BootRead
namespace FormLang.Machine.BootPorts
open Proc BootTables BootLong
variable {f g : File} {p q n : Nat} {w : Writes}

private theorem opcode {bs : Array UInt8} (a : matchesAt f q bs = true)
    (start : 0x100000 ≤ q) (top : q < 0x122000) (lo : q ≤ p) (hi : p < q + bs.size) :
    f[p - 0xff000]? = bs[p-q]? := by
  unfold matchesAt at a
  have e := eq_of_beq a
  have size := congrArg Array.size e
  rw [Array.size_extract] at size
  conv => rhs; rw [← e, Array.getElem?_extract, size, ite_eq_left (by omega)]
  rw [index, ite_eq_left top, show 4096 + (q - 0x100000) + (p-q) = p - 0xff000 by omega]

private theorem opEq {bs : Array UInt8} (a : matchesAt f q bs = true)
    (b : matchesAt g q bs = true) (start : 0x100000 ≤ q) (top : q < 0x122000)
    (lo : q ≤ p) (hi : p < q + bs.size) : f[p - 0xff000]? = g[p - 0xff000]? :=
  (opcode a start top lo hi).trans (opcode b start top lo hi).symm

private theorem outEq (a : outs f q n = some w) (b : outs g q n = some w)
    (lo : q ≤ p) (hi : p < q + 4*n) : f[index p]? = g[index p]? := by
  induction n generalizing q w with
  | zero => omega
  | succ n ih =>
    rw [outs] at a b
    simp [guard, bind, Option.bind_eq_some_iff, pure] at a b
    obtain ⟨⟨u,v⟩,x,hx,y,hy,t,ht,rfl⟩ := a
    obtain ⟨⟨r,s⟩,z,hz,d,hd,l,hl,e⟩ := b
    cases e
    by_cases h : p = q
    · rw [h,u,r]
    by_cases h1 : p = q+1
    · rw [h1]; exact BootRead.unique hx hz (i := 0) (by decide)
    by_cases h2 : p = q+2
    · rw [h2,v,s]
    by_cases h3 : p = q+3
    · rw [h3]; exact BootRead.unique hy hd (i := 0) (by decide)
    exact ih ht hl (by omega) (by omega)

private theorem msrEq (a : msrs f = some w) (b : msrs g = some w)
    (lo : 0x1001af ≤ p) (hi : p < 0x1001cf) : f[p - 0xff000]? = g[p - 0xff000]? := by
  simp [msrs, guard, bind, Option.bind_eq_some_iff, pure] at a b
  obtain ⟨⟨_,a1,a2,a3,a4,a5⟩,_,_,x,ax,y,ay,z,az,t,at',rfl⟩ := a
  obtain ⟨⟨_,b1,b2,b3,b4,b5⟩,_,_,u,bu,v,bv,r,br,s,bs,e⟩ := b
  simp only [List.cons.injEq, Prod.mk.injEq] at e
  obtain ⟨⟨_,dx⟩,⟨_,rfl⟩,⟨rfl,rfl⟩,_⟩ := e
  have h : u = x := by omega
  subst u

  by_cases h0 : p < 0x1001b2
  · exact opEq a1 b1 (by decide) (by decide) lo h0
  by_cases h1 : p < 0x1001b6
  · exact BootRead.text ax bu (by decide) (Nat.le_of_not_gt h0) h1 (Nat.lt_trans hi (by decide))
  by_cases h2 : p < 0x1001bb
  · exact opEq a2 b2 (by decide) (by decide) (Nat.le_of_not_gt h1) h2
  by_cases h3 : p < 0x1001bf
  · exact BootRead.text ay bv (by decide) (Nat.le_of_not_gt h2) h3 (Nat.lt_trans hi (by decide))
  by_cases h4 : p < 0x1001c4
  · exact opEq a3 b3 (by decide) (by decide) (Nat.le_of_not_gt h3) h4
  by_cases h5 : p < 0x1001c8
  · exact BootRead.text az br (by decide) (Nat.le_of_not_gt h4) h5 (Nat.lt_trans hi (by decide))
  by_cases h6 : p < 0x1001c9
  · exact opEq a4 b4 (by decide) (by decide) (Nat.le_of_not_gt h5) h6
  by_cases h7 : p < 0x1001cd
  · exact BootRead.text at' bs (by decide) (Nat.le_of_not_gt h6) h7 (Nat.lt_trans hi (by decide))
  exact opEq a5 b5 (by decide) (by decide) (Nat.le_of_not_gt h7) hi
theorem same {i j : Inputs} {f g : File} {k l : Kernel.Image}
    (a : Kernel.Certified i f k) (b : Kernel.Certified j g l)
    {p : Nat} (lo : 0x1001af ≤ p) (hi : p < 0x100203) :
    f[p - 0xff000]? = g[p - 0xff000]? := by
  obtain ⟨_,_,_,m,o⟩ := BootLong.setup a.long
  obtain ⟨_,_,_,r,s⟩ := BootLong.setup b.long
  by_cases h : p < 0x1001cf
  · exact msrEq m r lo h
  have e := outEq o s (Nat.le_of_not_gt h) hi
  rw [index, ite_eq_left (by omega), show 4096 + (p - 0x100000) = p - 0xff000 by omega] at e
  exact e

end FormLang.Machine.BootPorts
