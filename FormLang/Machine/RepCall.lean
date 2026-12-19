import FormLang.Machine.RawMemory
import FormLang.Machine.Resolve
import FormLang.Machine.Observable

namespace FormLang.Machine.RepCall
open Proc RawMemory RawMemory.Helper

def Away (t : CPU) (b : Word) : Helper → Prop
  | kCopy | kFill => Outside (t.r .di) 1 0 (t.r .dx).toNat b
  | kZero => Outside (t.r .di) 1 0 (t.r .si).toNat b
  | kSetWords => Outside (t.r .di) 8 0 (t.r .dx).toNat b
  | kPrefix | kVacant => True

def Safe (t : CPU) (h : Helper) := ∀ i < 8, Away t (t.f.sp + UInt64.ofNat i) h

theorem unchanged (t : CPU) (h : Helper) (b : Word) (sep : Away t b h) :
    (body t h).f.mem b = t.f.mem b := by
  cases h with
  | kCopy => exact (copy_result t).1.2.2.2.2.1 b sep
  | kZero => exact (zero_result t).2.2.2.2.1 b sep
  | kFill => exact (fill_result t).2.2.2.2.1 b sep
  | kSetWords => exact (words_result t).2.2.2.2.1 b sep
  | _ => rfl

def popped (u : CPU) (sp : Word) := {u with f := {u.f with sp := sp}}

theorem exact_ret (t : CPU) (h : Helper) (sep : Safe t h) :
    Ctrl.ret.exec 0 (body t h) =
      ((readLE t.f.mem t.f.sp 8).toNat, popped (body t h) (t.f.sp + 8)) := by
  apply Prod.ext
  · cases h with
    | kCopy => exact (copy_result t).1.2.2.2.2.2.2 sep
    | kZero => exact (zero_result t).2.2.2.2.2.2 sep
    | kFill => exact (fill_result t).2.2.2.2.2.2 sep
    | kSetWords => exact (words_result t).2.2.2.2.2.2 sep
    | _ => rfl
  · cases h <;> rfl

def symbol : Helper → String × Nat
  | kCopy => ("kCopy",3)
  | kZero => ("kZero",2)
  | kFill => ("kFill",3)
  | kPrefix => ("kPrefix",3)
  | kVacant => ("kVacant",2)
  | kSetWords => ("kSetWords",3)

theorem registered (c : Bool) (h : Helper) :
    h ∈ helpers c ↔ ((symbol h).1,(symbol h).2,entry c h) ∈ (Raw.mk c).entries := by
  cases c <;> cases h <;> decide

theorem checked (f : Array UInt8) (c : Bool) (ok : RawMemory.check f c = true)
    (h : Helper) (mem : h ∈ helpers c) (t : CPU) (sep : Safe t h) :
    RawMemory.run f c false (entry c h) t h =
      some ((readLE t.f.mem t.f.sp 8).toNat, popped (body t h) (t.f.sp + 8)) := by
  simp only [RawMemory.check,List.all_eq_true,beq_iff_eq] at ok
  simp [RawMemory.run,mem,ok h mem,exact_ret t h sep]

/-- CALL stores a machine word. The bound rules out truncating a logical PC. -/
theorem call_return (f : Array UInt8) (c : Bool) (ok : RawMemory.check f c = true)
    (h : Helper) (reg : ((symbol h).1,(symbol h).2,entry c h) ∈ (Raw.mk c).entries)
    (t : CPU) (fall : Nat) (fits : fall < 2^64)
    (sep : Safe ((Ctrl.call (entry c h)).exec fall t).2 h) :
    let p := (Ctrl.call (entry c h)).exec fall t
    RawMemory.run f c false p.1 p.2 h = some (fall,popped (body p.2 h) t.f.sp) := by
  dsimp only [Ctrl.exec] at sep ⊢
  rw [checked f c ok h ((registered c h).mpr reg) _ sep]
  dsimp only
  rw [(push_pop _ _).1,(push_pop _ _).2,show (UInt64.ofNat fall).toNat = fall from Nat.mod_eq_of_lt fits]

/-- Linked instruction RAM is stable from helper entry through RET. -/
theorem code_frame (t : CPU) (h : Helper) (c : Bool) (g : Helper)
    (sep : ∀ i < g.bytes.size, Away t (UInt64.ofNat (entry c g + i)) h) :
    ∀ i < g.bytes.size, let b := UInt64.ofNat (entry c g + i)
      (Ctrl.ret.exec 0 (body t h)).2.f.mem b = t.f.mem b :=
  fun i hi => unchanged t h _ (sep i hi)

end FormLang.Machine.RepCall
