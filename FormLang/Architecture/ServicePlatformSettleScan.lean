import FormLang.Architecture.ServicePlatformSettleStep

/-! All cuts of the zero check after the live reset RET. The PC remains at
    REPE SCASQ until the last comparison. Only the inspected prefix is
    assumed zero. The memory and the non-scan registers are unchanged. -/
namespace FormLang.Architecture.ServicePlatformSettleScan
open Backend.X64 BootByteWalk
open BootSerialReturn (S)
open ServicePlatformSettleStep ServicePlatformSettleDecode
open ServicePlatformInitABI (flags)
open Sys.KBootQuota (data)

structure Cursor (x : XSt) (i : Bool) (j : Nat) (y : XSt) : Prop where
  mem : y.m.mem = x.m.mem
  stable : Dispatch.Low.Stable x y
  regs : ∀ r, r ≠ 0 → r ≠ 1 → r ≠ 7 → y.r r = x.r r
  ptr : y.r 7 = 8 * data i + 8*j
  count : y.r 1 = 1024 - j
  acc : y.r 0 = 0
  df : y.df = false
  zf : y.zf = true

def next (j : Nat) := if j = 1024 then 0x10052f else 0x10052c

variable {m : Bytes} {x y : XSt} {i : Bool} {j : Nat}

private theorem preload (txt : ServicePlatformYieldText.Text m)
    (job : x.r 3 = BootPair.token i) (df : x.df = false)
    (base : x.m.mem (BootPair.token i + 24) = 8 * data i) (t : S) :
    ∃ y, Path m (atPC t x 0x100521) (atPC t y (next 0)) 3 ∧ Cursor x i 0 y := by
  obtain ⟨a,b,c,_⟩ := scan txt
  let y := (Dispatch.Low.touch x (x.r 3+24)).set 7 (x.m.mem (x.r 3+24))
  refine ⟨flags ((y.set 1 1024).set 0 0) false true,
    .step a (.step b (.step c (.refl _))),rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,?_,?_,rfl,rfl,df,rfl⟩
  · intro r a b c
    change ((y.set 1 1024).set 0 0).r r = _
    simp only [y, set_r, ite_eq_right a, ite_eq_right b, ite_eq_right c]
    rfl
  · change x.m.mem (x.r 3+24) = 8 * data i + 8*0
    simp only [job,base,Nat.mul_zero,Nat.add_zero]

private theorem advance (h : Cursor x i j y) (lt : j < 1024)
    (clear : x.m.mem (8 * data i + 8*j) = 0) : Cursor x i (j+1) (scanWord y) := by
  have ptr : y.r 7 + 8 < 2^64 := by
    have d : data i ≤ 0x111000 / 8 := by cases i <;> decide
    rw [h.ptr]; omega
  refine ⟨h.mem,h.stable.trans ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,?_,?_,?_,h.acc,h.df,?_⟩
  · intro r a b c
    simp only [scanWord, set_r, ite_eq_right b, ite_eq_right c]
    exact h.regs r a b c
  · change (if y.df then (y.r 7 + 2^64 - 8) % 2^64 else (y.r 7 + 8) % 2^64) = _
    rw [h.df, ite_eq_right (by decide), Nat.mod_eq_of_lt ptr,h.ptr]
    omega
  · change y.r 1 - 1 = _
    rw [h.count]; omega
  · change decide (y.r 0 % 2^64 = y.m.mem (y.r 7) % 2^64) = true
    rw [h.acc,h.ptr,h.mem,clear]; rfl

private theorem advancePC (t : S) (h : Cursor x i j y) (lt : j < 1024)
    (p : Cursor x i (j+1) (scanWord y)) :
    act .scan 3 (atPC t y (next j)) = atPC t (scanWord y) (next (j+1)) := by
  have ne : y.r 1 ≠ 0 := by rw [h.count]; omega
  simp only [act,atPC,ne,ite_false,p.zf,p.count,next,ite_eq_right (show j ≠ 1024 by omega)]
  by_cases last : j + 1 = 1024
  · rw [last]; rfl
  · simp [last]; omega

theorem cut (txt : ServicePlatformYieldText.Text m)
    (job : x.r 3 = BootPair.token i) (df : x.df = false)
    (base : x.m.mem (BootPair.token i + 24) = 8 * data i) (t : S)
    (le : j ≤ 1024) (clear : ∀ k, k < j → x.m.mem (8 * data i + 8*k) = 0) :
    ∃ y, Path m (atPC t x 0x100521) (atPC t y (next j)) (3+j) ∧ Cursor x i j y := by
  induction j with
  | zero => exact preload txt job df base t
  | succ j ih =>
    obtain ⟨y,path,h⟩ := ih (by omega) (fun k hk => clear k (by omega))
    have p := advance h le (clear j (by omega))
    have op : fetch m (next j) = some (.scan,3) := by
      rw [next,ite_eq_right (by omega)]; exact (scan txt).2.2.2.1
    refine ⟨scanWord y,?_,p⟩
    refine path.trans (k := 1) (.step op ?_)
    rw [advancePC t h le p]
    exact .refl _

#print axioms cut
end FormLang.Architecture.ServicePlatformSettleScan
