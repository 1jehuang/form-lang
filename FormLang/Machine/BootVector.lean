import FormLang.Machine.KernelLink
import FormLang.Machine.BootRead
namespace FormLang.Machine.BootVector
open Proc BootTables EntryBytes
variable {f g : File} {q p r : Nat}
private def Push (f : File) (q : Nat) (v : Int) :=
  BootTables.readLE f q 1 = some 106 ∧
  ∃ x, BootTables.readLE f (q+1) 1 = some x ∧ signed 1 x = v
private theorem parts {t v : Int} {err : Bool}
    (h : decode f q = some (t, if err then [v] else [v,0])) :
    Push f q (if err then v else 0) ∧ (err = false → Push f (q+2) v) ∧
    jump f (q + if err then 2 else 4) = some t := by
  unfold decode at h
  cases a : BootTables.readLE f q 1 <;> simp [a] at h
  rename_i op
  by_cases o : op = 106 <;> simp [o, guard] at h
  case neg => contradiction
  cases b : BootTables.readLE f (q+1) 1 <;> simp [b] at h
  cases c : BootTables.readLE f (q+2) 1 <;> simp [c] at h
  rename_i op₂
  by_cases e : op₂ = 106 <;> simp [e] at h
  · cases d : BootTables.readLE f (q+3) 1 <;> simp [d] at h
    cases j : jump f (q+4) <;> cases err <;> simp [j] at h
    exact ⟨⟨by rw [a,o],_,b,h.2.2⟩,fun _ => ⟨by rw [c,e],_,d,h.2.1⟩,by simp [j,h.1]⟩
  · cases j : jump f (q+2) <;> cases err <;> simp [j] at h
    exact ⟨⟨by rw [a,o],_,b,h.2⟩,by simp,by simp [j,h.1]⟩
private theorem disp {s : Bool} {t : Int}
    (a : BootTables.readLE f q 1 = some (if s then 235 else 233)) (b : jump f q = some t) :
    ∃ x, BootTables.readLE f (q+1) (if s then 1 else 4) = some x ∧
      (↑(q + (if s then 2 else 5)) : Int) + signed (if s then 1 else 4) x = t := by
  cases s <;> simp [jump,a,guard] at b ⊢
  · cases e : BootTables.readLE f (q+1) 4 <;> simp [e] at b
    exact ⟨_,rfl,b⟩
  · cases e : BootTables.readLE f (q+1) 1 <;> simp [e] at b
    exact ⟨_,rfl,b⟩

private theorem pushEq {v : Int} (a : Push f q v) (b : Push g q v)
    (start : 0x100000 ≤ q) (lo : q ≤ p) (hi : p < q+2) (top : p < 0x122000) :
    f[p - 0xff000]? = g[p - 0xff000]? := by
  by_cases h : p = q
  · exact BootRead.text a.1 b.1 start lo (by omega) top
  obtain ⟨x,hx,u⟩ := a.2
  obtain ⟨y,hy,w⟩ := b.2
  have := BootRead.signed_eq hx hy (u.trans w.symm)
  subst y
  exact BootRead.text hx hy (by omega) (by omega) (by omega) top

private theorem pad {bs : BootTables.Image} (a : matchesAt f q bs = true)
    (start : 0x100000 ≤ q) (lo : q ≤ p) (hi : p < q + bs.size) (top : p < 0x122000) :
    f[p - 0xff000]? = bs[p-q]? := by
  simp only [matchesAt,beq_iff_eq,index,ite_eq_left (show q < 0x122000 by omega)] at a
  have z := congrArg Array.size a
  simp only [Array.size_extract] at z
  have e := congrArg (fun x : Array UInt8 => x[p-q]?) a
  simp only [Array.getElem?_extract] at e
  rw [ite_eq_left (by omega), show 4096 + (q-0x100000) + (p-q) = p-0xff000 by omega] at e
  exact e

private theorem decoded {i : Inputs} {k : Kernel.Image} (a : Kernel.Certified i f k)
    (h : r < 33) : decode f (vector r) = some (0x100452,pushes r) := by
  have t := a.tables
  simp only [BootTables.accept,Bool.and_eq_true,List.all_eq_true,List.mem_range,decide_eq_true_eq] at t
  exact t.2 r h

theorem same {i j : Inputs} {f g : File} {k l : Kernel.Image}
    (a : Kernel.Certified i f k) (b : Kernel.Certified j g l)
    {p : Nat} (lo : 0x100220 ≤ p) (hi : p < 0x100430) :
    f[p - 0xff000]? = g[p - 0xff000]? := by
  let n := (p - 0x100220) / 16
  have hn : n < 33 := by unfold n; omega
  have left : vector n ≤ p := by unfold vector n; omega
  have right : p < vector (n+1) := by unfold vector n; omega
  have start : 0x100000 ≤ vector n := by unfold vector; omega
  have top : p < 0x122000 := by omega
  have u := parts (err := hasError n) (v := ↑n) (decoded a hn)
  have w := parts (err := hasError n) (v := ↑n) (decoded b hn)
  by_cases first : p < vector n + 2
  · exact pushEq u.1 w.1 start left first top
  by_cases second : p < jumpPC n
  · unfold jumpPC at second
    have e : hasError n = false := by
      cases h : hasError n <;> simp [h] at second ⊢ <;> omega
    exact pushEq (u.2.1 e) (w.2.1 e) (by omega) (by omega) (by split at second <;> omega) top
  have js : 0x100000 ≤ jumpPC n := by unfold jumpPC; omega
  let s := decide (27 ≤ n)
  obtain ⟨ao,ap,sz⟩ := gap a.headers n hn
  obtain ⟨bo,bp,_⟩ := gap b.headers n hn
  by_cases opcode : p = jumpPC n
  · exact BootRead.text ao bo js (by omega) (by omega) top
  by_cases tail : endPC n s ≤ p
  · have es : 0x100000 ≤ endPC n s := by unfold endPC; omega
    rw [← sz] at right
    exact (pad ap es tail right top).trans (pad bp es tail right top).symm
  obtain ⟨x,hx,tx⟩ := disp (s := s) ao u.2.2
  obtain ⟨y,hy,ty⟩ := disp (s := s) bo w.2.2
  have := BootRead.signed_eq hx hy (Int.add_left_cancel (tx.trans ty.symm))
  subst y
  unfold endPC at tail
  exact BootRead.text hx hy (by omega) (by omega) (by split at tail <;> rename_i h <;> simp [h] <;> omega) top

end FormLang.Machine.BootVector
