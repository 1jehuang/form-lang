import FormLang.Stage2.HostPortPrintArgs
import FormLang.Stage2.HostPortResetMachine
import FormLang.Stage2.HostPortResetEndpoint

/-! The common 2/3/5/6 branch up to `print`. Even the unused value at
9995 must really be fetched. Only after all three MOVs does the handler
select the logger and compare the count with its single-write bound. -/
namespace FormLang.Stage2.HostPort.Print
open Artifact (Bytes)
open LinuxExec (State)
open LinuxSeed (verify hostWords)
open CheckedIO (fetched cmp)
open SimdGuest.Host (lower)

private def base (x : State) := (x.setFlags true false).set .rbx (UInt64.ofNat (lower 9980))

def operands (x : State) (ev : Event) (a n : Nat) : State :=
  let src := (base x).set .rsi (UInt64.ofNat a)
  let count := src.set .rcx (UInt64.ofNat n)
  cmp (count.set .rdi (UInt64.ofNat (ev.before 9995))) ev.command 3

variable {bs : Bytes} {w : Window} {x : State} {ip a n : Nat} {ev : Event} {data : List Nat}

private theorem select (ok : verify bs = true) (w : Window)
    (cmd : (x.reg .rdx).toNat = 2 ∨ (x.reg .rdx).toNat = 3) :
    CheckedIO.Steps bs w.env 0x19c (x.setFlags true false) 0x1ab (base x) 5 := by
  let u := cmp x (x.reg .rdx).toNat 2
  let v := x.setFlags true false
  refine .step (op := .basic (.cmpI 32 2 2)) (len := 3) (next := 0x19f) (y := u)
    (fetched ok rfl) ?_ ?_
  · change some (0x19f,cmp v ((x.reg .rdx).toNat % 2^32) 2) = _
    rw [Nat.mod_eq_of_lt (show (x.reg .rdx).toNat < 2^32 by omega)]; rfl
  refine .step (op := .basic (.jcc .below (-52))) (len := 2) (next := 0x1a1) (y := u)
    (fetched ok rfl) ?_ ?_
  · have cf : u.cf = false := decide_eq_false (by omega : ¬(x.reg .rdx).toNat < 2)
    change (if u.cf then LinuxExec.jump 0x1a1 (-52) u else some (0x1a1,u)) = _
    rw [cf]; rfl
  refine .step (op := .basic (.cmpI 32 2 6)) (len := 3) (next := 0x1a4) (y := v)
    (fetched ok rfl) ?_ ?_
  · change some (0x1a4,cmp u ((x.reg .rdx).toNat % 2^32) 6) = _
    rcases cmd with h | h <;> rw [h] <;> rfl
  refine .step (op := .basic (.jcc .above (-57))) (len := 2) (next := 0x1a6) (y := v)
    (fetched ok rfl) rfl ?_
  exact .step (op := .basic (.mov 3 0x100137e0)) (len := 5) (fetched ok rfl) rfl .refl

private theorem loads (req : Request bs w ev ip x) (ok : verify bs = true)
    (pkt : Packet a data ev) :
    CheckedIO.Steps bs w.env 0x1ab (base x) 0x252 (operands x ev a data.length) 5 := by
  let u := (base x).set .rsi (UInt64.ofNat a)
  let v := u.set .rcx (UInt64.ofNat data.length)
  let z := v.set .rdi (UInt64.ofNat (ev.before 9995))
  let y := operands x ev a data.length
  refine .step (op := .basic (.load 6 3 128)) (len := 7) (next := 0x1b2) (y := u)
    (fetched ok rfl) ?_ ?_
  · have rd := req.load (i := 9996) (by decide)
    rw [pkt.addr] at rd
    change (Hardware.MemoryAccess.load w.env x.mem (lower 9996) 8).toOption.bind
      (fun i => some (0x1b2,(base x).set .rsi (UInt64.ofNat i))) = _
    rw [rd]; rfl
  refine .step (op := .basic (.load 1 3 136)) (len := 7) (next := 0x1b9) (y := v)
    (fetched ok rfl) ?_ ?_
  · have rd := req.load (i := 9997) (by decide)
    rw [pkt.len] at rd
    change (Hardware.MemoryAccess.load w.env x.mem (lower 9997) 8).toOption.bind
      (fun i => some (0x1b9,u.set .rcx (UInt64.ofNat i))) = _
    rw [rd]; rfl
  refine .step (op := .basic (.load 7 3 120)) (len := 4) (next := 0x1bd) (y := z)
    (fetched ok rfl) ?_ ?_
  · change (Hardware.MemoryAccess.load w.env x.mem (lower 9995) 8).toOption.bind
      (fun i => some (0x1bd,v.set .rdi (UInt64.ofNat i))) = _
    rw [req.load (by decide)]; rfl
  refine .step (op := .basic (.cmpI 32 2 3)) (len := 3) (next := 0x1c0) (y := y)
    (fetched ok rfl) ?_ ?_
  · change some (0x1c0,cmp z ((x.reg .rdx).toNat % 2^32) 3) = _
    have cmd := pkt.command
    rw [req.rdx,Nat.mod_eq_of_lt (show ev.command < 2^32 by omega)]; rfl
  refine .step (op := .basic (.jcc .belowEq 140)) (len := 6) (fetched ok rfl) ?_ .refl
  have take : (y.cf || y.zf) = true := by
    change (decide (ev.command < 3) || decide (ev.command = 3)) = true
    rcases pkt.command with e|e <;> rw [e] <;> rfl
  change (if y.cf || y.zf then LinuxExec.jump 0x1c6 140 y else some (0x1c6,y)) = _
  rw [take]; rfl

structure Loaded (bs : Bytes) (w : Window) (x : State) (ev : Event) (a n : Nat) : Prop where
  dispatch : Dispatch.Steps bs 0x180 x 0x19c (x.setFlags true false) 6
  reads : CheckedIO.Steps bs w.env 0x19c (x.setFlags true false) 0x252 (operands x ev a n) 10
  count : ((operands x ev a n).reg .rcx).toNat = n
  source : ((operands x ev a n).reg .rsi).toNat = a

theorem load (req : Request bs w ev ip x) (ok : verify bs = true) (pkt : Packet a data ev) :
    Loaded bs w x ev a data.length := by
  have cmd : (x.reg .rdx).toNat = 2 ∨ (x.reg .rdx).toNat = 3 := by rw [req.rdx]; exact pkt.command
  refine ⟨Dispatch.log ok cmd,(select ok w cmd).trans (loads req ok pkt),?_,?_⟩
  · exact Nat.mod_eq_of_lt (pkt.len ▸ req.ram.bounded 9997 (by decide) : data.length < 2^64)
  · exact Nat.mod_eq_of_lt (pkt.addr ▸ req.ram.bounded 9996 (by decide) : a < 2^64)

theorem count_guard (ok : verify bs = true) (w : Window) (count : (x.reg .rcx).toNat = n) :
    CheckedIO.Steps bs w.env 0x252 x (if n ≤ 0x20000 then 0x25f else 0x16d) (cmp x n 0x20000) 2 := by
  let y := cmp x n 0x20000
  refine .step (op := .basic (.cmpI 64 1 0x20000)) (len := 7) (next := 0x259) (y := y)
    (fetched ok rfl) ?_ ?_
  · change some (0x259,cmp x ((x.reg .rcx).toNat % 2^64) 0x20000) = _
    rw [Nat.mod_eq_of_lt (x.reg .rcx).toNat_lt,count]
  refine .step (op := .basic (.jcc .above (-242))) (len := 6) (fetched ok rfl) ?_ .refl
  have take : (!y.cf && !y.zf) = decide (¬ n ≤ 0x20000) := by
    apply Bool.eq_iff_iff.mpr
    simp [y,cmp,State.setFlags]; omega
  change (if !y.cf && !y.zf then LinuxExec.jump 0x25f (-242) y else some (0x25f,y)) = _
  rw [take]
  by_cases h : n ≤ 0x20000
  · rw [ite_eq_left h,decide_eq_false (fun bad => bad h)]; rfl
  · rw [ite_eq_right h,decide_eq_true h]; rfl

/-- An oversized log never reaches LODS, a stack store, or write(2). -/
theorem oversized (req : Request bs w ev ip x) (ok : verify bs = true) (pkt : Packet a data ev)
    (tooLong : 0x20000 < data.length) :
    Loaded bs w x ev a data.length ∧ ∃ y,
      CheckedIO.Steps bs w.env 0x252 (operands x ev a data.length) 0x16d y 2 ∧
      y.mem = x.mem ∧ y.reg .rsp = x.reg .rsp ∧ CheckedIO.Bad bs w y := by
  have h := load req ok pkt
  have stop := count_guard ok w h.count
  rw [ite_eq_right (Nat.not_le.mpr tooLong)] at stop
  exact ⟨h,_,stop,rfl,rfl,CheckedIO.bad ok w _⟩

end FormLang.Stage2.HostPort.Print
