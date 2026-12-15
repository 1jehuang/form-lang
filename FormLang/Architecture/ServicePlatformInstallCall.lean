import FormLang.Architecture.ServicePlatformInstallWriter
import FormLang.Architecture.ServicePlatformInstallMemory

namespace FormLang.Architecture.ServicePlatformInstallCall
open ServicePlatformInstallStep ServicePlatformInstallMemory
open BootByteWalk (Bytes word readLE)
open ServicePlatformFirstWrites (put readback)

def back (s : State) : State :=
  {s with pc := s.pc+5, ax := s.ax/65536, di := s.di+16, ram := save s.ram s.di s.ax s.dx (s.pc+5)}

private theorem slot (m : Bytes) (di ax dx ret : Nat) (hi : di < 0x102820)
    (bound : ret < 2^64) : word (save m di ax dx ret) 0x10cf48 = ret := by
  let pushed := put m 0x10cf48 ret
  have frame (p n : Nat) (hp : di+8 ≤ p) :
      readLE (save m di ax dx ret) p n = readLE pushed p n := by
    induction n generalizing p with
    | zero => rfl
    | succ n ih =>
      rw [readLE, readLE.eq_2 pushed p n, ih _ (by omega)]
      unfold save
      rw [ServicePlatformInstallStore.off _ _ _ _ _ (.inr hp)]
  exact (frame 0x10cf48 8 (by omega)).trans ((readback m _ ret).trans (Nat.mod_eq_of_lt bound))

theorem call {s : State} {d : Nat} (txt : Text s.ram)
    (inst : fetch s.ram s.pc = some (.call d,5)) (dst : s.pc+5+d = 0x100125)
    (lo : 0x102000 ≤ s.di) (hi : s.di < 0x102820) (sp : s.sp = 0x10cf50)
    (w : s.ax < 2^32) : Path s (back s) 8 := by
  refine .step inst ?_
  simp only [act, sp]
  have run := ServicePlatformInstallWriter.body
    (s := {s with pc := s.pc+5+d, sp := 0x10cf48, ram := put s.ram 0x10cf48 (s.pc+5)})
    (txt.put (p := 0x10cf48) (v := s.pc+5) (by decide)) dst lo w
  have ret := slot s.ram s.di s.ax s.dx (s.pc+5) hi (by omega)
  unfold save at ret
  simp only [ServicePlatformInstallWriter.written, ret] at run
  simpa only [back, save, sp] using run

#print axioms call
end FormLang.Architecture.ServicePlatformInstallCall
