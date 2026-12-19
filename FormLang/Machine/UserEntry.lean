import FormLang.Machine.Supervisor

namespace FormLang.Machine.UserEntry
open Proc GateOrigins Spine Supervisor
open TrapReturn (W)

variable {i : Inputs} {f : File} {k : Kernel.Image}

/-- Post-SYSCALL registers (RCX holds the continuation), or a user hardware
    frame under the BootTables CPU error convention. -/
inductive Arrival where
  | syscall (sp flags : W) (r : TrapStart.GPR)
  | vector (j : Fin 33) (error ip flags sp : Int) (r : TrapStart.GPR)

def words (a : Arrival) : TrapStart.Words := match a with
  | .syscall sp flags r => TrapStart.bootSys sp flags r
  | .vector j error ip flags sp r =>
    let w := BitVec.ofInt 64
    TrapStart.trap r (TrapStart.tailWords (w j.val)
      (w (if BootTables.hasError j.val then error else 0)) (w ip) 35 (w flags) (w sp) 27)

def ram (a : Arrival) (m : RAM) : RAM := match a with
  | .syscall sp _ _ => writeLE m 0x122050 (UInt64.ofNat sp.toNat) 8
  | .vector .. => m

theorem length (a : Arrival) : (words a).length = 22 := by cases a <;> rfl

theorem intact (h : Kernel.Admitted i f k) (a : Arrival) {m}
    (init : PhysicalFetch.intact f m) : PhysicalFetch.intact f (ram a m) := by
  cases a with
  | syscall sp _ _ => exact TrapFrame.savedRSP h.elf init (UInt64.ofNat sp.toNat)
  | vector => exact init

theorem syscall (sp flags : W) (r : TrapStart.GPR) (m : RAM) :
    let a := Arrival.syscall sp flags r
    readLE (ram a m) 0x122050 8 = UInt64.ofNat sp.toNat ∧
    words a = TrapStart.trap (fun q => if q = .r11 then flags else r q)
      (TrapStart.tailWords 256 0 (r .rcx) 35 flags sp 27) :=
  ⟨read_write_q m 0x122050 (UInt64.ofNat sp.toNat), (TrapStart.syscall sp flags r).1⟩

theorem dispatch (a : Arrival) (ticks : W) :
    (TrapStart.route (words a) ticks).pc = 0x10048d := by
  have cs : TrapStart.view (words a) 144 = 35 := by cases a <;> rfl
  simp [TrapStart.route, cs] <;> split <;> rfl

def event : Arrival → W
  | .syscall .. => 256
  | .vector j .. => BitVec.ofInt 64 j.val

def normalized : Arrival → W
  | .syscall .. => 0
  | .vector j error .. => BitVec.ofInt 64 (if BootTables.hasError j.val then error else 0)

theorem acknowledgement (a : Arrival) (ticks : W) :
    let x := TrapStart.route (words a) ticks
    x.stack = words a ∧ x.ticks = ticks ∧
    x.portWrite = (if event a = 32 then some (32,32) else none) ∧
    TrapStart.view x.stack 120 = event a ∧ TrapStart.view x.stack 128 = normalized a := by
  have cs : TrapStart.view (words a) 144 = 35 := by cases a <;> rfl
  have v : TrapStart.view (words a) 120 = event a := by cases a <;> rfl
  have e : TrapStart.view (words a) 128 = normalized a := by cases a <;> rfl
  by_cases hv : event a = 32 <;>
    simp only [TrapStart.route, cs, v, e, hv, ne_eq, show (35 : W) ≠ 8 by decide, not_false_eq_true,
      ite_true, ite_false, not_true_eq_false, and_self]

theorem vectorEntry (h : Kernel.Admitted i f k) (j : Fin 33) (error ip flags sp : Int)
    (r : TrapStart.GPR) (ticks : W) :
    TrapStart.interrupt f j.val error [ip,35,flags,sp,27] r ticks =
      some (TrapStart.route (words (.vector j error ip flags sp r)) ticks) :=
  (TrapStart.vectorEntry h.toCertified.tables h.save j.val j.isLt error ip 35 flags sp 27 r ticks).2

/-- Execute the installed gate and stub before the common register pushes. -/
def gated (m : RAM) (f : File) (j : Fin 33) (error ip flags sp : Int)
    (r : TrapStart.GPR) (ticks : W) : Option TrapStart.Exit := do
  let (pc,s) ← InstalledGates.deliver m f j.val (BootTables.cpu j.val error [ip,35,flags,sp,27])
  guard (pc = 0x100452)
  return TrapStart.route (TrapStart.trap r (s.map (BitVec.ofInt 64))) ticks

theorem delivery (h : Kernel.Admitted i f k) (before : BootPages.RAM) {m : RAM}
    (j : Fin 33) (installed : InstalledGates.fetch m j.val =
      InstalledGates.fetch (BootRAM.pushed f before) j.val)
    (error ip flags sp : Int) (r : TrapStart.GPR) (ticks : W) :
    gated m f j error ip flags sp r ticks =
      some (TrapStart.route (words (.vector j error ip flags sp r)) ticks) := by
  have d := BootRAM.deliver h.toCertified before j.val j.isLt error [ip,35,flags,sp,27]
  unfold InstalledGates.deliver at d
  unfold gated InstalledGates.deliver
  rw [installed, d]
  rfl

end FormLang.Machine.UserEntry
