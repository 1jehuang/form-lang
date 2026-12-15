import FormLang.Architecture.ServicePilotTrapLink

/-! Convert the walker's 512 normalized table keys per page back to the
caller's 512 aligned physical words. Preserve the A/D bits the walk really
left, not merely an equivalent copy of the cold image. Unaligned keys on
table pages are not model table words and keep their prior raw value. -/
namespace FormLang.Architecture.ServicePilotRestoreRaw
open Backend.X64
open ServicePilotKeptMasked (Masked)
open ServicePilotTrapLink (unview view_unview)
open ServicePilotIretReady (view)
open Sys.KBootPages (Tenant)

def raw (out : XSt) (old : Nat → Nat) : XSt :=
  {out with m := {out.m with mem := unview out.m.mem old}}

theorem off (out : XSt) (old : Nat → Nat) {a} (h : ¬ Masked a) :
    (raw out old).m.mem a = out.m.mem a := ite_eq_right h

/-- At every aligned table slot the physical word has exactly the last
normalized value, including the hardware-set bits. -/
theorem slot (out : XSt) (old : Nat → Nat) (t : Tenant) (l i : Nat)
    (hl : l < 4) (hi : i < 512) :
    (raw out old).m.mem ((Sys.KBootPages.root t+l)*4096+8*i) =
      out.m.mem ((Sys.KBootPages.root t+l)*4096+i) := by
  have mask : Masked ((Sys.KBootPages.root t+l)*4096+8*i) := by
    cases t <;> simp only [Masked,Sys.KBootPages.root] <;> omega
  have aligned : ((Sys.KBootPages.root t+l)*4096+8*i) % 8 = 0 := by omega
  simp only [raw, unview, mask, aligned, ite_true]
  exact congrArg out.m.mem (by omega)

theorem byteTables {b : ByteArray} {out : XSt} (t : BootCacheLive.Tables b out.m.mem)
    (old : Nat → Nat) : ServicePilotTableBridge.ByteTables b (raw out old).m.mem := by
  intro tenant l hl i hi
  rw [slot out old tenant l i hl hi]
  exact t tenant l hl i hi

theorem normalized (out : XSt) (old : Nat → Nat) (t : Tenant) (l i : Nat)
    (hl : l < 4) (hi : i < 512) :
    view (raw out old).m.mem ((Sys.KBootPages.root t+l)*4096+i) =
      out.m.mem ((Sys.KBootPages.root t+l)*4096+i) := by
  apply view_unview
  · cases t <;> simp only [Masked,Sys.KBootPages.root] <;> omega
  · simp [Nat.add_mod, Nat.mod_eq_of_lt (show i < 4096 by omega), hi]

theorem private_byte (out : XSt) (old : Nat → Nat) (a : Nat)
    (h : 0x107000 ≤ a ∧ a < 0x109000 ∨ 0x10cf50 ≤ a ∧ a < 0x10d000 ∨ 0x117000 ≤ a) :
    Scrub.Low.byte (raw out old) a = Scrub.Low.byte out a := by
  unfold Scrub.Low.byte
  rw [off out old (a := cell a) (by unfold Masked cell; omega)]

#print axioms slot
#print axioms normalized
#print axioms byteTables
#print axioms private_byte

end FormLang.Architecture.ServicePilotRestoreRaw
