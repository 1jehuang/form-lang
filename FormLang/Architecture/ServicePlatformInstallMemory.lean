import FormLang.Architecture.ServicePlatformInstallStep

/-! Specification of live IDT writes in execution order, including the shared CALL slot. -/
namespace FormLang.Architecture.ServicePlatformInstallMemory
open BootByteWalk ServicePlatformInstallDecode ServicePlatformInstallStore
open ServicePlatformFirstWrites (put)
open ServicePlatformInstallStep (State Text Path)

/-- One CALL and the four 16-bit gate stores. RET leaves its bytes in RAM. -/
def save (m : Bytes) (di ax dx ret : Nat) :=
  gate (put m 0x10cf48 ret) di ax dx

def entries (m : Bytes) : Nat → Bytes
  | 0 => m
  | j+1 => save (entries m j) (0x102000+16*j) (readLE m (0x100d14+4*j) 4) 0x8e00 0x100097

def timer (m : Bytes) := save (entries m 32) 0x102200 0x100223 0x8e00 0x1000a3
def first (m : Bytes) := save (timer m) 0x102800 0x100229 0xee00 0x1000b7
def installed (m : Bytes) := save (first m) 0x102810 0x100232 0xee00 0x1000c1

theorem off (m : Bytes) (di ax dx ret a : Nat) (sp : a < 0x10cf48 ∨ 0x10cf50 ≤ a)
    (outside : a < di ∨ di+8 ≤ a) : save m di ax dx ret a = m a :=
  (ServicePlatformInstallStore.off _ _ _ _ _ outside).trans
    (ServicePlatformFirstWrites.off _ _ _ _ sp)

theorem keep {m : Bytes} {di ax dx ret} (txt : Text m) (lo : 0x102000 ≤ di) :
    Text (save m di ax dx ret) := by
  apply txt.keep
  intro a _ hi
  exact off m _ _ _ _ a (by omega) (by omega)

theorem early (m : Bytes) (j a : Nat) (lo : a < 0x102000) : entries m j a = m a := by
  induction j with
  | zero => rfl
  | succ j ih => rw [entries,off _ _ _ _ _ a (by omega) (by omega),ih]

theorem low (m : Bytes) (a : Nat) (lo : a < 0x102000) : installed m a = m a := by
  rw [installed,off _ _ _ _ _ a (by omega) (by omega),first,
    off _ _ _ _ _ a (by omega) (by omega),timer,off _ _ _ _ _ a (by omega) (by omega),early _ _ _ lo]

theorem text {m : Bytes} (h : Text m) (j : Nat) : Text (entries m j) :=
  h.keep fun a _ hi => early m j a (by omega)

#print axioms off
#print axioms keep
#print axioms early
#print axioms low
#print axioms text
end FormLang.Architecture.ServicePlatformInstallMemory
