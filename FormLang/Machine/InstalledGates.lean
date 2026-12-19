import FormLang.Machine.BootTables
import FormLang.Machine.BootElf
import FormLang.Machine.ProcRAM

namespace FormLang.Machine.InstalledGates
open BootTables

/-- Contiguous little endian byte stores at nonwrapping physical addresses. -/
def put (m : Proc.RAM) (a v : Nat) : Nat → Proc.RAM
  | 0 => m
  | n+1 => fun p => if p.toNat = a then UInt8.ofNat v else put m (a+1) (v/256) n p

def get (m : Proc.RAM) (a : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => (m (UInt64.ofNat a)).toNat + 256 * get m (a+1) n

theorem away (m : Proc.RAM) (a v n : Nat) (p : UInt64)
    (h : p.toNat < a ∨ a+n ≤ p.toNat) : put m a v n p = m p := by
  induction n generalizing a v with
  | zero => rfl
  | succ n ih =>
    simp only [put, ite_eq_right (by omega : p.toNat ≠ a)]
    exact ih _ _ (by omega)

theorem congrGet {m r : Proc.RAM} {a n : Nat} (h : a+n ≤ 2^64)
    (e : ∀ p : UInt64, a ≤ p.toNat → p.toNat < a+n → m p = r p) : get m a n = get r a n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    have ha : (UInt64.ofNat a).toNat = a := UInt64.toNat_ofNat'.trans (Nat.mod_eq_of_lt (by omega))
    rw [get, get, e _ (by rw [ha]; omega) (by rw [ha]; omega), ih (by omega) (fun p l u => e p (by omega) (by omega))]

theorem same (m : Proc.RAM) (a v n : Nat) (h : a+n ≤ 2^64) :
    get (put m a v n) a n = v % 256^n := by
  induction n generalizing a v with
  | zero => simp [get, Nat.mod_one]
  | succ n ih =>
    have t : get (put m a v (n+1)) (a+1) n = get (put m (a+1) (v/256) n) (a+1) n := by
      apply congrGet (by omega)
      intro p l u
      simp only [put, ite_eq_right (by omega : p.toNat ≠ a)]
    rw [get, t, ih _ _ (by omega), Nat.pow_succ', Nat.mod_mul]
    simp only [put, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (show a < 2^64 by omega), ite_true, UInt8.toNat_ofNat']

theorem skip (m : Proc.RAM) (a v n b k : Nat) (h : b+k ≤ 2^64)
    (d : b+k ≤ a ∨ a+n ≤ b) : get (put m a v n) b k = get m b k :=
  congrGet h fun p l u => away _ _ _ _ _ (by omega)

/-- Successful CS and data segment loads set accessed, successful LTR sets busy.
Only these implicit descriptor effects are included. -/
def flags (m : Proc.RAM) (a : Nat) (mask : UInt8) :=
  put m a ((m (UInt64.ofNat a)) ||| mask).toNat 1

def init (m : Proc.RAM) :=
  let s := flags (flags m 0x12200d 1) 0x122015 1
  let t := put (put s 0x123004 0x16d000 8) 0x123066 104 2
  flags (put (put t 0x12202a 0x3000 2) 0x12202c 0x12 1) 0x12202d 2

def slot (i : Nat) := 0x123070 + 16*i

def step (m : Proc.RAM) (i : Nat) :=
  put (put (put m (slot i) (vector i) 2) (slot i+2) 0x8e000008 4)
    (slot i+6) (vector i/65536) 2

def loop (m : Proc.RAM) : Nat → Proc.RAM
  | 0 => m
  | n+1 => step (loop m n) n

def setup (m : Proc.RAM) : Proc.RAM := loop (init m) 33

theorem untouched (m : Proc.RAM) (n : Nat) (p : UInt64)
    (h : ∀ i, i < n → p.toNat < slot i ∨ slot i+8 ≤ p.toNat) : loop m n p = m p := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have := h n (by omega)
    rw [loop, step, away _ _ _ _ _ (by omega), away _ _ _ _ _ (by omega),
      away _ _ _ _ _ (by omega), ih (fun i hi => h i (by omega))]

theorem frame (m : Proc.RAM) (p : UInt64)
    (cs : p.toNat ≠ 0x12200d) (ds : p.toNat ≠ 0x122015)
    (gd : p.toNat < 0x12202a ∨ 0x12202e ≤ p.toNat)
    (sp : p.toNat < 0x123004 ∨ 0x12300c ≤ p.toNat)
    (io : p.toNat < 0x123066 ∨ 0x123068 ≤ p.toNat)
    (idt : ∀ i, i < 33 → p.toNat < slot i ∨ slot i+8 ≤ p.toNat) : setup m p = m p := by
  rw [setup, untouched _ _ _ idt]
  unfold init flags
  repeat rw [away _ _ _ _ _ (by omega)]

theorem fields (m : Proc.RAM) : get (setup m) 0x123004 8 = 0x16d000 ∧
    get (setup m) 0x123066 2 = 104 ∧ get (setup m) 0x12202a 2 = 0x3000 ∧
    get (setup m) 0x12202c 1 = 0x12 := by
  have e (a n : Nat) (h : a+n ≤ slot 0) : get (setup m) a n = get (init m) a n := by
    unfold slot at h
    apply congrGet (by omega)
    exact fun p l u => untouched _ _ _ fun i _ => Or.inl (by unfold slot; omega)
  refine ⟨?_,?_,?_,?_⟩ <;> rw [e _ _ (by decide)] <;> unfold init flags
  all_goals repeat rw [skip _ _ _ _ _ _ (by decide) (by decide)]
  all_goals rw [same _ _ _ _ (by decide)]

theorem loopPrefix (m : Proc.RAM) (i n : Nat) (hi : i < n) (p : UInt64)
    (hp : p.toNat < slot i+8) : loop m n p = step (loop m i) i p := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [loop]
    by_cases e : i = n
    · subst i; rfl
    have h : p.toNat < slot n := by unfold slot at *; omega
    rw [step, away _ _ _ _ _ (by omega), away _ _ _ _ _ (by omega),
      away _ _ _ _ _ (by omega), ih (by omega)]

def fetch (m : Proc.RAM) (i : Nat) : Gate :=
  ⟨get m (slot i) 2, get m (slot i+2) 4, get m (slot i+6) 2, get m (slot i+8) 8⟩

theorem packed (m : Proc.RAM) (i : Nat) (hi : i < 33) :
    fetch (setup m) i = { gate (vector i) with upper := get m (slot i+8) 8 } := by
  have bound : slot i+16 ≤ 2^64 := by unfold slot; omega
  have low (a n : Nat) (h : a+n ≤ slot i+8) :
      get (setup m) a n = get (step (loop (init m) i) i) a n :=
    congrGet (by omega) fun p _ u => loopPrefix _ _ _ hi p (by omega)
  have high : get (setup m) (slot i+8) 8 = get m (slot i+8) 8 := by
    apply congrGet (by omega)
    intro p l u
    unfold slot at l u
    apply frame <;> try omega
    intro j hj
    unfold slot
    omega
  unfold fetch gate
  rw [high, low _ 2 (by omega), low _ 4 (by omega), low (slot i+6) 2 (by omega)]
  unfold step
  rw [skip _ _ _ _ _ _ (by omega) (by omega), skip _ _ _ _ _ _ (by omega) (by omega),
    same _ _ _ _ (by omega), skip _ _ _ _ _ _ (by omega) (by omega),
    same _ _ _ _ (by omega), same _ _ _ _ (by omega)]

/-- Only the untouched upper qwords need survive intervening boot writes. -/
def preservesUpper (m : Proc.RAM) (f : Image) (before : Nat → Nat) : Prop :=
  ∀ i, i < 33 → ∀ p : UInt64, slot i+8 ≤ p.toNat → p.toNat < slot i+16 →
    m p = UInt8.ofNat (BootElf.load f before p.toNat)

theorem zeroGet (a n : Nat) : get (fun _ => 0) a n = 0 := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => rw [get, ih]; rfl

theorem loaded {m : Proc.RAM} {f : Image} {before : Nat → Nat}
    (ok : BootElf.accept f = true) (keep : preservesUpper m f before)
    (i : Nat) (hi : i < 33) : fetch (setup m) i = gate (vector i) := by
  have z : get m (slot i+8) 8 = get (fun _ => 0) (slot i+8) 8 := by
    apply congrGet (by unfold slot; omega)
    intro p l u
    rw [keep i hi p l u]
    unfold slot at l u
    rw [BootElf.bss ok before (by omega) (by omega)]
    rfl
  rw [packed m i hi, z, zeroGet]
  rfl

theorem fromLoad {f : Image} (ok : BootElf.accept f = true) (before : Nat → Nat)
    (i : Nat) (hi : i < 33) :
    fetch (setup (fun p => UInt8.ofNat (BootElf.load f before p.toNat))) i = gate (vector i) :=
  loaded (before := before) ok (fun _ _ _ _ _ => rfl) i hi

def deliver (m : Proc.RAM) (f : Image) (i : Nat) (stack : List Int) : Option (Int × List Int) := do
  let g := fetch m i
  guard (16*i+15 ≤ 527)
  guard (g.control == 0x8e000008 && g.upper == 0)
  let (pc,ws) ← decode f g.target
  return (pc,ws ++ stack)

theorem bridge {m : Proc.RAM} {f : Image} {before : Nat → Nat}
    (ok : BootElf.accept f = true) (keep : preservesUpper m f before)
    (h : accept f = true) (i : Nat) (hi : i < 33) (stack : List Int) :
    (fetch (setup m) i).target = vector i ∧
    decode f (fetch (setup m) i).target = some (0x100452, pushes i) ∧
    deliver (setup m) f i stack = dispatch f i stack := by
  have ⟨hg,ht,hl,_⟩ := installed i hi
  have hf := loaded ok keep i hi
  rw [hf, ht]
  refine ⟨rfl, ?_, ?_⟩
  · simp only [accept, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
    exact h.2 i hi
  · unfold lookup at hg
    simp only [deliver, dispatch, (layout h).2.2, hl, guard, pure, bind, Option.bind, ite_true, hg, hf]

theorem trap {m : Proc.RAM} {f : Image} {before : Nat → Nat}
    (ok : BootElf.accept f = true) (keep : preservesUpper m f before)
    (h : accept f = true) (i : Nat) (hi : i < 33) (error : Int) (stack : List Int) :
    deliver (setup m) f i (cpu i error stack) =
      some (0x100452, (i : Int) :: (if hasError i then error else 0) :: stack) :=
  (bridge ok keep h i hi _).2.2.trans (toTrap h i hi error stack)

end FormLang.Machine.InstalledGates
