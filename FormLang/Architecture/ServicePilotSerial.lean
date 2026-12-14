import FormLang.Architecture.ServicePilotConsole

/-! Control projection of native/serial_window.inc. Status bytes, decoded
lengths, commit outcomes and acknowledgement matches are arbitrary. Count
line-status reads only, assuming each port operation and service returns.
This is not a compiler proof, device deadline or UART delivery guarantee. -/
namespace FormLang.Architecture.ServicePilotSerial

structure Input where
  status : Nat → UInt8
  length : Nat → Nat
  committed : Nat → Bool
  released : Nat → Bool

abbrev Progress := Nat × Bool

def transfer (status : Nat → UInt8) (tx : Bool) (i : Nat) : Nat → Progress
  | 0 => (i,false)
  | n+1 =>
    let s := status i
    if s &&& 0x1e != 0 then (i+1,false)
    else if s &&& (if tx then 0x20 else 1) != 0 then (i+1,true)
    else transfer status tx (i+1) n

theorem error_first {status : Nat → UInt8} {i : Nat} (bad : status i &&& 0x1e ≠ 0)
    (tx : Bool) (n : Nat) : transfer status tx i (n+1) = (i+1,false) := by
  simp [transfer,bad]

theorem timeout (tx : Bool) (i n : Nat) : transfer (fun _ => 0) tx i n = (i+n,false) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => cases tx <;> simp [transfer,ih,Nat.add_assoc,Nat.add_comm 1]

theorem budget (status : Nat → UInt8) (tx : Bool) (i n : Nat) :
    (transfer status tx i n).1 ≤ i+n := by
  induction n generalizing i with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    specialize ih (i+1)
    simp only [transfer]; split
    · simp
    · split <;> split <;> omega

def batch (x : Input) (tx : Bool) (fuel i : Nat) : Nat → Progress
  | 0 => (i,true)
  | n+1 => let p := transfer x.status tx i fuel
           if p.2 then batch x tx fuel p.1 n else p

theorem batch_bound (x : Input) (tx : Bool) (fuel i n : Nat) :
    (batch x tx fuel i n).1 ≤ i+n*fuel := by
  induction n generalizing i with
  | zero => simp [batch]
  | succ n ih =>
    have h := budget x.status tx i fuel
    specialize ih (transfer x.status tx i fuel).1
    simp only [batch,Nat.succ_mul]; split <;> omega

/-- Oracles indexed by the number of reads already made, so even lengths
and stop decisions that depend on prior delays are allowed. -/
def round (x : Input) (fuel i : Nat) : Progress :=
  let h := batch x false fuel i 2
  let n := x.length h.1
  if !h.2 || n > 268 then (h.1,false) else
  let p := batch x false fuel h.1 n
  if !p.2 || !x.committed p.1 then (p.1,false) else
  let r := batch x true fuel p.1 3
  if !r.2 then r else
  let a := batch x false fuel r.1 1
  (a.1,a.2 && x.released a.1)

theorem round_bound (x : Input) (fuel i : Nat) : (round x fuel i).1 ≤ i+274*fuel := by
  have hh := batch_bound x false fuel i 2
  generalize eh : batch x false fuel i 2 = h at hh
  unfold round; rw [eh]; simp only
  split
  · simp only; omega
  rename_i ok
  have len : x.length h.1 ≤ 268 := by simp at ok; exact ok.2
  have hp := batch_bound x false fuel h.1 (x.length h.1)
  have cap := Nat.mul_le_mul_right fuel len
  generalize batch x false fuel h.1 (x.length h.1) = p at hp ⊢
  split
  · simp only; omega
  have hr := batch_bound x true fuel p.1 3
  generalize batch x true fuel p.1 3 = r at hr ⊢
  split
  · omega
  have ha := batch_bound x false fuel r.1 1
  simp only; omega

def window (x : Input) (fuel i : Nat) : Nat → Progress
  | 0 => (i,true)
  | n+1 => let r := round x fuel i
           if r.2 then window x fuel r.1 n else r

theorem window_bound (x : Input) (fuel i n : Nat) :
    (window x fuel i n).1 ≤ i+n*(274*fuel) := by
  induction n generalizing i with
  | zero => simp [window]
  | succ n ih =>
    have h := round_bound x fuel i
    specialize ih (round x fuel i).1
    rw [window,Nat.succ_mul]; split <;> omega

def run (x : Input) (fuel : Nat) : Progress :=
  let hello := batch x true fuel 0 5
  if hello.2 then window x fuel hello.1 6 else hello

theorem run_bound (x : Input) (fuel : Nat) : (run x fuel).1 ≤ 1649*fuel := by
  have h := batch_bound x true fuel 0 5
  have w := window_bound x fuel (batch x true fuel 0 5).1 6
  unfold run; simp only; split <;> omega

theorem combined {b : ByteArray} (ok : ServicePilotConsole.check b) (x : Input) (first last : Bool)
    (ready : Nat → Bool) :
    let p := run x 1000000
    p.1 + (ServicePilotConsole.result b p.2 first last ready).1 ≤
      if p.2 then 1681000000 else 1664000000 := by
  intro p
  have h : p.1 ≤ 1649*1000000 := run_bound x _
  have d := ServicePilotConsole.bounded ok p.2 first last ready
  cases e : p.2 <;> rw [e] at d <;> simp at d ⊢ <;> omega

end FormLang.Architecture.ServicePilotSerial
