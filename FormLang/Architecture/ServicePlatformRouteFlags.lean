import FormLang.Architecture.ServicePlatformExitReport

/-! Replay the valid row up to AND AL and reuse the original suffix verbatim. -/
namespace FormLang.Architecture.ServicePlatformRouteFlags
open BootSerialReturn Backend.X64ShippedAccept

def flags (s : S) (cf zf : Bool) : S := {s with x := {s.x with cf, zf}}

private def Dead (p : Nat) : Prop :=
  ∀ {lsr} {s t : S} {n}, s.pc = p → BootSerialReturn.Run lsr fixed s t n → t.pc = BootSerialAccess.outer.ra →
    ∀ cf zf, BootSerialReturn.Run lsr fixed (flags s cf zf) t n

private theorem replay {p len : Nat} {op : Op} (fetch : fixed p = some (op,len))
    (away : p ≠ BootSerialAccess.outer.ra)
    (tail : ∀ {lsr} {s t : S} {n}, s.pc = p → BootSerialReturn.Run lsr fixed (BootSerialReturn.exec lsr op len s) t n →
      t.pc = BootSerialAccess.outer.ra → ∀ cf zf,
      BootSerialReturn.Run lsr fixed (BootSerialReturn.exec lsr op len (flags s cf zf)) t n) : Dead p := by
  intro lsr s t n pc r endpc cf zf
  cases r with
  | refl => exact (away (pc.symm.trans endpc)).elim
  | step f rest =>
    have eq := (congrArg fixed pc).trans fetch
    rw [eq] at f
    cases f
    exact .step eq (tail pc rest endpc cf zf)

private theorem propagate {p q len : Nat} {op : Op} (fetch : fixed p = some (op,len))
    (away : p ≠ BootSerialAccess.outer.ra)
    (next : ∀ lsr (s : S), s.pc = p → (BootSerialReturn.exec lsr op len s).pc = q)
    (comm : ∀ lsr s cf zf, BootSerialReturn.exec lsr op len (flags s cf zf) = flags (BootSerialReturn.exec lsr op len s) cf zf)
    (d : Dead q) : Dead p := by
  apply replay fetch away
  intro lsr s t n pc r endpc cf zf
  rw [comm]
  exact d (next lsr s pc) r endpc cf zf

private theorem prefix_dead : Dead 0x1003cc := by
  refine propagate (op := .movRaxMem 3 32) (len := 4) (q := 0x1003d0) (by decide) (by decide)
    (by intro l s h; simp only [BootSerialReturn.exec,h] <;> rfl) (by intros; rfl) ?_
  refine propagate (op := .call (0x101010 - 0x1003d5)) (len := 5) (q := 0x101010) (by decide) (by decide)
    (by intro l s h; simp only [BootSerialReturn.exec,h] <;> rfl) (by intros; rfl) ?_
  refine propagate (op := .movRdiRax) (len := 3) (q := 0x101013) (by decide) (by decide)
    (by intro l s h; simp only [BootSerialReturn.exec,h] <;> rfl) (by intros; rfl) ?_
  refine propagate (op := .movEcx 16) (len := 5) (q := 0x101018) (by decide) (by decide)
    (by intro l s h; simp only [BootSerialReturn.exec,h] <;> rfl) (by intros; rfl) ?_
  refine propagate (op := .rolRdi 4) (len := 4) (q := 0x10101c) (by decide) (by decide)
    (by intro l s h; simp only [BootSerialReturn.exec,h] <;> rfl) (by intros; rfl) ?_
  refine propagate (op := .movEaxEdi) (len := 2) (q := 0x10101e) (by decide) (by decide)
    (by intro l s h; simp only [BootSerialReturn.exec,h] <;> rfl) (by intros; rfl) ?_
  exact replay (op := .andAl 15) (len := 2) (by decide) (by decide)
    (fun _ r _ _ _ => r)

theorem run_fixed {lsr} {s t : S} {n} (pc : s.pc = 0x1003cc) (r : BootSerialReturn.Run lsr fixed s t n)
    (endpc : t.pc = BootSerialAccess.outer.ra) (cf zf : Bool) :
    BootSerialReturn.Run lsr fixed (flags s cf zf) t n := prefix_dead pc r endpc cf zf

theorem run {m lsr} {s t : S} {n} (h : ServicePlatformExitSerial.code m = BootSerialReturn.code staged)
    (pc : s.pc = 0x1003cc) (r : BootSerialReturn.Run lsr (ServicePlatformExitSerial.code m) s t n)
    (endpc : t.pc = BootSerialAccess.outer.ra) (cf zf : Bool) :
    BootSerialReturn.Run lsr (ServicePlatformExitSerial.code m) (flags s cf zf) t n := by
  rw [h, code_eq staged_receipt] at r ⊢
  exact run_fixed pc r endpc cf zf

#print axioms run_fixed
#print axioms run
end FormLang.Architecture.ServicePlatformRouteFlags
