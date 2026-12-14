import FormLang.Architecture.ServicePilotWipe

/-! Terminal console projection. Assume sequential execution, intact returns,
forward LODSB, and that each IN and OUT completes. Count status reads, not
cycles. The oracle supplies bit 5 of each line status read. No UART fidelity,
interrupt delivery or instruction-by-instruction simulation is assumed proved. -/
namespace FormLang.Architecture.ServicePilotConsole
open Sys.KBootPages (le)
open ServicePilotWipe (code exitOps registers)
open Backend.X64 (XSt execL)

def header : ByteArray := ⟨#[0xb9,16,0,0,0,0x48,0xc1,0xc7,4,0x89,0xf8,0x24,15,
  0x3c,10,0x72,2,4,0x27,4,0x30,0xe8,0x24,0,0,0,0xe2,0xe9,0xbe,0xc0,7,16,0,
  0xbb,16,0,0,0,0xeb,10]⟩

def writer : ByteArray := ⟨#[0xac,0x84,0xc0,0x74,0x2c,0xe8,2,0,0,0,0xeb,0xf4,
  0x88,0xc4,0x66,0xba,0xfd,3,0x41,0xb8,0x40,0x42,15,0,0xec,0xa8,0x20,0x75,12,
  0x41,0xff,0xc8,0x75,0xf6,0xbb,17,0,0,0,0xeb,8,0x88,0xe0,0x66,0xba,0xf8,3,0xee,0xc3]⟩

def messages := " FORM BOOT DONE\n\x00FORM BOOT FAIL\n\x00".toUTF8

def check (b : ByteArray) := b.extract 0x1601 0x1629 == header &&
  b.extract 0x1633 0x1664 == writer && b.extract 0x17c0 0x17e1 == messages

def limit (b : ByteArray) := le (b.extract 0x1633 0x1664) 20 4

def count (b : ByteArray) (success : Bool) :=
  if success then le (b.extract 0x1601 0x1629) 1 4 + (b.extract 0x17c0 0x17d0).size
  else (b.extract 0x17d1 0x17e0).size

/-- Each recursive step consumes one line-status read. -/
def poll (ready : Nat → Bool) (i : Nat) : Nat → Nat × Bool
  | 0 => (i,false)
  | n+1 => if ready i then (i+1,true) else poll ready (i+1) n

theorem polls (ready : Nat → Bool) (i n : Nat) :
    (poll ready i n).1 ≤ i+n ∧ ((poll ready i n).2 = false → (poll ready i n).1 = i+n) := by
  induction n generalizing i with
  | zero => simp [poll]
  | succ n ih =>
    rw [poll]; split
    · simp
    · simpa [Nat.add_assoc,Nat.add_comm 1] using ih (i+1)

def send (ready : Nat → Bool) (budget i : Nat) : Nat → Nat × Bool
  | 0 => (i,true)
  | n+1 => let r := poll ready i budget
           if r.2 then send ready budget r.1 n else r

theorem reads (ready : Nat → Bool) (budget i n : Nat) :
    (send ready budget i n).1 ≤ i+n*budget := by
  induction n generalizing i with
  | zero => simp [send]
  | succ n ih =>
    have h := (polls ready i budget).1
    specialize ih (poll ready i budget).1
    simp only [send,Nat.succ_mul]; split <;> omega

/-- Failure first scans before reporting. Either scan error bypasses all
remaining diagnostics. Timeout overrides the prior status. -/
def result (b : ByteArray) (success firstOK lastOK : Bool) (ready : Nat → Bool) : Nat × Nat :=
  let bad := le (code b) 85 4
  if !success && !firstOK then (0,bad) else
  let r := send ready (limit b) 0 (count b success)
  (r.1, if !lastOK then bad else if !r.2 then le (b.extract 0x1633 0x1664) 35 4
    else if success then le (b.extract 0x1601 0x1629) 34 4 else le (code b) 75 4)

theorem bounded {b : ByteArray} (ok : check b) (s f l : Bool) (ready : Nat → Bool) :
    (result b s f l ready).1 ≤ if s then 32000000 else 15000000 := by
  simp only [check,Bool.and_eq_true,beq_iff_eq] at ok
  have len := congrArg ByteArray.size ok.2
  rw [show messages.size = 33 by decide +kernel, ByteArray.size_extract] at len
  have h := reads ready (limit b) 0 (count b s)
  have lim : limit b = 1000000 := by unfold limit; rw [ok.1.2]; decide +kernel
  have c : count b s = if s then 32 else 15 := by
    unfold count; rw [ok.1.1,ByteArray.size_extract,ByteArray.size_extract]
    have e : le header 1 4 = 16 := by decide +kernel
    rw [e]; have big : 0x17e1 ≤ b.size := by omega
    rw [Nat.min_eq_left (show 0x17d0 ≤ b.size by omega),Nat.min_eq_left (show 0x17e0 ≤ b.size by omega)]
  unfold result; split
  · exact Nat.zero_le _
  · simp only; apply Nat.le_trans h; rw [lim,c]; split <;> decide

theorem publicStatus {b : ByteArray} (ok : check b) (wipe : ServicePilotWipe.check b)
    (s f l : Bool) (ready : Nat → Bool) (x : XSt) (q : Nat) (hq : q < 16) :
    let r := result b s f l ready
    (r.2 = 16 ∨ r.2 = 17 ∨ r.2 = 18) ∧
    (execL exitOps (x.set 3 r.2)).r q = if q = 0 then r.2 else if q = 4 then 0x11b020 else 0 := by
  refine ⟨?_, registers _ q hq⟩
  simp only [check,Bool.and_eq_true,beq_iff_eq] at ok
  have eq := beq_iff_eq.mp (Bool.and_eq_true_iff.mp wipe).2
  simp only [result,eq,ok.1.1,ok.1.2]
  split <;> simp only <;> repeat' first | split | decide +kernel

theorem success_iff {b : ByteArray} (ok : check b) (wipe : ServicePilotWipe.check b)
    (s f l : Bool) (ready : Nat → Bool) :
    (result b s f l ready).2 = 16 ↔ s ∧ l ∧ (send ready (limit b) 0 (count b s)).2 := by
  simp only [check,Bool.and_eq_true,beq_iff_eq] at ok
  have eq := beq_iff_eq.mp (Bool.and_eq_true_iff.mp wipe).2
  have good : le header 34 4 = 16 := by decide +kernel
  have timeout : le writer 35 4 = 17 := by decide +kernel
  have failed : le ServicePilotWipe.bytes 75 4 = 17 := by decide +kernel
  have dirty : le ServicePilotWipe.bytes 85 4 = 18 := by decide +kernel
  simp only [result,eq,ok.1.1,ok.1.2,good,timeout,failed,dirty]
  generalize (send ready (limit b) 0 (count b s)).2 = sent
  cases s <;> cases f <;> cases l <;> cases sent <;> simp

theorem stalled (i n : Nat) : poll (fun _ => false) i n = (i+n,false) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => simp [poll,ih,Nat.add_assoc,Nat.add_comm 1]

end FormLang.Architecture.ServicePilotConsole
