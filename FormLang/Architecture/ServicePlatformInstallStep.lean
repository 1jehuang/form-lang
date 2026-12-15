import FormLang.Architecture.ServicePlatformInstallDecode
import FormLang.Architecture.ServicePlatformInstallStore
import FormLang.Architecture.ServicePlatformFirstWrites

/-! Byte-memory execution of IDT setup. Fetch from the current RAM, including after CALL and gate stores. -/
namespace FormLang.Architecture.ServicePlatformInstallStep
open BootByteWalk ServicePlatformInstallDecode ServicePlatformInstallStore
open ServicePlatformFirstWrites (put)

/-- Only the registers consumed by this code. The incoming DF is clear from
CLD. All addresses in the successful linked path fit without wrapping. -/
structure State where
  pc : Nat
  ax : Nat
  cx : Nat
  dx : Nat
  si : Nat
  di : Nat
  sp : Nat
  idtr : List UInt8
  ram : Bytes

def fetch (m : Bytes) (pc : Nat) : Option (Op × Nat) :=
  if 0x10007d ≤ pc ∧ pc < 0x1000c9 then
    decode ((ServiceLoader.block m 0x10007d 76).drop (pc-0x10007d))
  else if 0x100125 ≤ pc ∧ pc < 0x10013e then
    decode ((ServiceLoader.block m 0x100125 25).drop (pc-0x100125))
  else none

def act (op : Op) (len : Nat) (s : State) : State :=
  let z := {s with pc := s.pc+len}
  match op with
  | .mov 0 v => {z with ax := v}
  | .mov 1 v => {z with cx := v}
  | .mov 2 v => {z with dx := v}
  | .mov 6 v => {z with si := v}
  | .mov _ v => {z with di := v}
  | .lods => {z with ax := readLE s.ram s.si 4, si := s.si+4}
  | .call d => {z with pc := z.pc+d, sp := s.sp-8, ram := put s.ram (s.sp-8) z.pc}
  | .loop back =>
    let c := if s.cx = 0 then 2^64-1 else s.cx-1
    {z with cx := c, pc := if c = 0 then z.pc else z.pc-back}
  | .lidt p => {z with idtr := ServiceLoader.block s.ram p 10}
  | .store r off => {z with ram := store s.ram (s.di+off) (if r = 0 then s.ax else s.dx)}
  | .selector off v => {z with ram := store s.ram (s.di+off) v}
  | .shr n => {z with ax := (s.ax % 2^32) / 2^(n%32)}
  | .add n => {z with di := s.di+n}
  | .ret => {z with pc := word s.ram s.sp, sp := s.sp+8}

def run : Nat → State → Option State
  | 0, s => some s
  | n+1, s => do
    let (op,len) ← fetch s.ram s.pc
    run n (act op len s)

inductive Path : State → State → Nat → Prop where
  | refl (s) : Path s s 0
  | step {s t op len n} : fetch s.ram s.pc = some (op,len) →
      Path (act op len s) t n → Path s t (n+1)

variable {s t u : State} {n k : Nat}

theorem Path.trans (p : Path s t n) (q : Path t u k) : Path s u (n+k) := by
  induction p with
  | refl => simpa using q
  | step f _ ih => rw [Nat.add_right_comm]; exact .step f (ih q)

theorem replay : run n s = some t ↔ Path s t n := by
  induction n generalizing s with
  | zero =>
    constructor
    · intro a; cases a; exact .refl _
    · intro a; cases a; rfl
  | succ n ih =>
    constructor
    · simp only [run,Option.bind_eq_bind,Option.bind_eq_some_iff]
      rintro ⟨⟨op,len⟩,f,p⟩
      exact .step f (ih.mp p)
    · intro a
      cases a with
      | step f p => rw [run,f]; exact ih.mpr p

structure Text (m : Bytes) : Prop where
  setup : ServiceLoader.block m 0x10007d 76 = PairedImage.idtSetup.data.toList
  writer : ServiceLoader.block m 0x100125 25 = PairedImage.gateWriter.data.toList

theorem Text.keep {m w} (txt : Text m) (same : ∀ a, 0x10007d ≤ a → a < 0x10013e → w a = m a) :
    Text w := by
  constructor
  · rw [← txt.setup]; apply congrArg List.ofFn; funext j; exact same _ (by omega) (by omega)
  · rw [← txt.writer]; apply congrArg List.ofFn; funext j; exact same _ (by omega) (by omega)

theorem Text.store {m p v} (txt : Text m) (lo : 0x10013e ≤ p) :
    Text (ServicePlatformInstallStore.store m p v) :=
  txt.keep fun a _ hi => ite_eq_right (by omega)

theorem Text.put {m p v} (txt : Text m) (lo : 0x10013e ≤ p) :
    Text (ServicePlatformFirstWrites.put m p v) :=
  txt.keep fun a _ hi => ServicePlatformFirstWrites.off _ _ _ _ (.inl (by omega))

#print axioms Path.trans
#print axioms replay
#print axioms Text.keep
#print axioms Text.store
#print axioms Text.put
end FormLang.Architecture.ServicePlatformInstallStep
