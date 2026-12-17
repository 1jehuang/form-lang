import FormLang.Stage2.HostPortPrintGuard
import FormLang.Stage2.HostPortGuestDeep

/-! Establish the exact string-op registers by executing the scaled LEA,
stack subtraction, two zero-extending 32-bit moves and JRCXZ. The buffer
is below both saved RIPs. It is neither the source qwords nor a guessed
out-of-band byte string. -/
namespace FormLang.Stage2.HostPort.Print
open Artifact (Bytes)
open LinuxExec (State)
open LinuxSeed (verify hostBase hostWords)
open CheckedIO (fetched subDIc)
open SimdGuest.Host (lower)

/-- Base virtual address and physical locations of the log scratch. -/
def buffer (w : Window) (n : Nat) := w.sp-8-n
def slot (w : Window) (n i : Nat) := stackByte w (buffer w n+i)

private def reserve (x : State) (a cmd n : Nat) : State :=
  let u := (x.set .rsi (UInt64.ofNat (lower a))).set .rdi (x.reg .rsp)
  let v := subDIc u
  let z := (v.set .rsp (v.reg .rdi)).set .r8 (UInt64.ofNat cmd)
  z.set .rdx (UInt64.ofNat n)

def allocated (x : State) (ev : Event) (a n : Nat) :=
  reserve (checked (operands x ev a n) a n) a ev.command n

/-- R8D and EDX retain the original command and length across the string
loop. `keep` lists only caller-live registers, not the scratch registers. -/
structure Saved (x : State) (cmd n : Nat) (u : State) : Prop where
  keep : ∀ q, Live q → u.reg q = x.reg q
  r9 : u.reg .r9 = x.reg .r9
  r10 : u.reg .r10 = x.reg .r10
  code : u.reg .r8 = UInt64.ofNat cmd
  length : u.reg .rdx = UInt64.ofNat n
  sp : u.reg .rsp = x.reg .rsp - UInt64.ofNat n
  df : u.df = false

structure Opened (bs : Bytes) (w : Window) (x : State) (ev : Event) (a n : Nat) : Prop where
  loaded : Loaded bs w x ev a n
  setup : CheckedIO.Steps bs w.env 0x252 (operands x ev a n)
    (if n = 0 then 0x2a5 else 0x289) (allocated x ev a n) 14
  saved : Saved x ev.command n (allocated x ev a n)
  mem : (allocated x ev a n).mem = x.mem

variable {bs : Bytes} {w : Window} {x u : State} {ip a n i cmd : Nat} {ev : Event} {data : List Nat}

private theorem reserve_steps (ok : verify bs = true) (w : Window)
    (addr : (x.reg .rsi).toNat = a) (size : (x.reg .rcx).toNat = n)
    (base : (x.reg .r15).toNat = hostBase) (code : (x.reg .rdx).toNat = cmd)
    (small : cmd < 2^32) (cap : n ≤ 0x20000) (start : a < hostWords) :
    CheckedIO.Steps bs w.env 0x275 x (if n = 0 then 0x2a5 else 0x289) (reserve x a cmd n) 7 := by
  let s := x.set .rsi (UInt64.ofNat (lower a))
  let t := s.set .rdi (x.reg .rsp)
  let v := subDIc t
  let y := v.set .rsp (v.reg .rdi)
  let z := y.set .r8 (UInt64.ofNat cmd)
  let last := reserve x a cmd n
  refine .step (op := .basic (.lea 6 15 6 8)) (len := 4) (next := 0x279) (y := s)
    (fetched ok rfl) ?_ ?_
  · have ea : x.reg .r15 + 8*x.reg .rsi = UInt64.ofNat (lower a) := by
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_add,UInt64.toNat_mul,base,addr,UInt64.toNat_ofNat']
      change (hostBase + 8*a%2^64)%2^64 = _
      rw [Nat.mod_eq_of_lt (show 8*a < 2^64 by unfold hostWords at start; omega)]; rfl
    change some (0x279,x.set .rsi (x.reg .r15 + 8*x.reg .rsi)) = _
    rw [ea]
  refine .step (op := .movDIsp) (len := 3) (next := 0x27c) (y := t) (fetched ok rfl) rfl ?_
  refine .step (op := .subDIc) (len := 3) (next := 0x27f) (y := v) (fetched ok rfl) rfl ?_
  refine .step (op := .movSPdi) (len := 3) (next := 0x282) (y := y) (fetched ok rfl) rfl ?_
  refine .step (op := .mov8dD) (len := 3) (next := 0x285) (y := z) (fetched ok rfl) ?_ ?_
  · change some (0x285,y.set .r8 (UInt64.ofNat ((x.reg .rdx).toNat % 2^32))) = _
    rw [code,Nat.mod_eq_of_lt small]
  refine .step (op := .movDc) (len := 2) (next := 0x287) (y := last) (fetched ok rfl) ?_ ?_
  · change some (0x287,z.set .rdx (UInt64.ofNat ((x.reg .rcx).toNat % 2^32))) = _
    rw [size,Nat.mod_eq_of_lt (show n < 2^32 by omega)]; rfl
  refine .step (op := .jrcxz 28) (len := 2) (fetched ok rfl) ?_ .refl
  have flag : (x.reg .rcx == 0) = decide (n = 0) := by
    apply Bool.eq_iff_iff.mpr
    rw [beq_iff_eq,decide_eq_true_eq,← UInt64.toNat_inj,size]; rfl
  change (if x.reg .rcx == 0 then LinuxExec.jump 0x289 28 last else some (0x289,last)) = _
  rw [flag]
  by_cases eq : n = 0
  · rw [ite_eq_left eq,decide_eq_true eq]; rfl
  · rw [ite_eq_right eq,decide_eq_false eq]; rfl

theorem open_buffer (req : Request bs w ev ip x) (ok : verify bs = true)
    (pkt : Packet a data ev) (span : Span a data.length) : Opened bs w x ev a data.length := by
  have h := load req ok pkt
  have guards := h.guards ok req.limit span
  have cmd := pkt.command
  have prep := reserve_steps (x := checked (operands x ev a data.length) a data.length)
    ok w h.source h.count req.base req.rdx (by omega) span.cap span.start
  refine ⟨h,guards.trans prep,⟨?_,rfl,rfl,rfl,rfl,rfl,req.df⟩,rfl⟩
  intro q live
  rcases live with rfl | rfl | rfl | rfl | rfl <;> rfl

theorem room (deep : Deep w n) : n ≤ w.sp-8 := by
  have h := deep.room
  unfold hostBase hostWords at h; omega

theorem inside (deep : Deep w n) (hi : i < n) : buffer w n + i < w.sp-8 := by
  have := room deep; unfold buffer; omega

theorem Saved.address (s : Saved x cmd n u) (deep : Deep w n) (entry : (x.reg .rsp).toNat = w.sp-8)
    (cap : n ≤ 0x20000) : (u.reg .rsp).toNat = buffer w n := by
  have exactN : (UInt64.ofNat n).toNat = n := Nat.mod_eq_of_lt (by omega)
  have enough : UInt64.ofNat n ≤ x.reg .rsp := by
    change (UInt64.ofNat n).toNat ≤ (x.reg .rsp).toNat
    rw [exactN,entry]; exact room deep
  rw [s.sp,UInt64.toNat_sub_of_le _ _ enough,entry,exactN]; rfl

end FormLang.Stage2.HostPort.Print
