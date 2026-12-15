import FormLang.Architecture.ServicePlatformInstallStep

namespace FormLang.Architecture.ServicePlatformInstallWriter
open ServicePlatformInstallStep ServicePlatformInstallStore BootByteWalk
open ServicePlatformInstallDecode (Op decode writer)

def written (s : State) : State :=
  let m := gate s.ram s.di s.ax s.dx
  {s with pc := word m s.sp, sp := s.sp+8, ax := s.ax/65536, di := s.di+16, ram := m}

private theorem atOffset {m : Bytes} {i len : Nat} {op : Op} (txt : Text m)
    (inst : decode ((PairedImage.gateWriter.data.toList ++ []).drop i) = some (op,len))
    (hi : i < 25) : fetch m (0x100125+i) = some (op,len) := by
  rw [fetch, ite_eq_right (by omega), ite_eq_left (by omega), txt.writer, Nat.add_sub_cancel_left]
  rwa [List.append_nil] at inst

/-- RET reads the post-store RAM, even when the stack aliases the gate. -/
theorem body {s : State} (txt : Text s.ram) (pc : s.pc = 0x100125)
    (di : 0x102000 ≤ s.di) (width : s.ax < 2^32) : Path s (written s) 7 := by
  cases s with
  | mk ip ax cx dx si p sp idtr ram =>
    change ip = _ at pc
    subst ip
    change 0x102000 ≤ p at di
    change ax < 2^32 at width
    obtain ⟨a,b,c,d,e,f,g⟩ := writer []
    have t1 := txt.store (p := p) (v := ax) (by omega)
    have t2 := t1.store (p := p+2) (v := 8) (by omega)
    have t3 := t2.store (p := p+4) (v := dx) (by omega)
    have t4 := t3.store (p := p+6) (v := ax/65536) (by omega)
    have fa := atOffset txt a (by decide)
    have fb := atOffset t1 b (by decide)
    have fc := atOffset t2 c (by decide)
    have fd := atOffset t3 d (by decide)
    have fe := atOffset t3 e (by decide)
    have ff := atOffset t4 f (by decide)
    have fg := atOffset t4 g (by decide)
    refine .step fa ?_
    refine .step fb ?_
    refine .step fc ?_
    refine .step fd ?_
    refine .step fe ?_
    simp only [act, Nat.mod_eq_of_lt width]
    exact .step ff (.step fg (.refl _))

#print axioms body
end FormLang.Architecture.ServicePlatformInstallWriter
