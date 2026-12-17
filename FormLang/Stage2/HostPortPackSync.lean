import FormLang.Backend.X64Abi
import FormLang.Stage2.HostPortPackMachine
import FormLang.Stage2.HostPortPackTLB

/-!
# Synchronizing the two transfer machines

The shadow is initialised from the *physical* caller, not a requested
post-state. Its cache and table fields are proof devices only. `Sync`
compares every GPR and observed flag, and every word in both arena halves.
-/
namespace FormLang.Stage2.HostPort.Pack
open Backend.X64 (XSt gnum)
open Hardware.SysVLeaf (Gpr)
open LinuxExec (State)
open LinuxSeed (hostWords)
open SimdGuest.Host (lower)
open LinuxPort (addr)

def regAt : Nat → Gpr
  | 0 => .rax | 1 => .rcx | 2 => .rdx | 3 => .rbx
  | 4 => .rsp | 5 => .rbp | 6 => .rsi | 7 => .rdi
  | 8 => .r8 | 9 => .r9 | 10 => .r10 | 11 => .r11
  | 12 => .r12 | 13 => .r13 | 14 => .r14 | _ => .r15

theorem regAt_num (r : Gpr) : regAt (gnum r) = r := by cases r <;> rfl

/-- No page table, cache or alignment premise on the caller. -/
def shadow (w : Window) (x : State) : XSt :=
  { m := {
      reg := fun i => (x.reg (regAt i)).toNat
      mem := w.word x.mem
      cr3 := 0, btb := fun _ => none, specCtrl := 0, cpl := 3, pkru := 0, tlb := table }
    cf := x.cf, zf := x.zf, df := x.df }

structure Sync (w : Window) (a : XSt) (x : State) : Prop where
  iso : Isolated a.m
  reg : ∀ r, a.r (gnum r) = (x.reg r).toNat
  cf : a.cf = x.cf
  zf : a.zf = x.zf
  df : a.df = x.df
  ram : ∀ i, i < hostWords → a.m.mem (addr i) = w.word x.mem (lower i)

variable {w : Window} {a b : XSt} {x y : State} {n v : Nat} {u : UInt64}

theorem initial (w : Window) (x : State) : Sync w (shadow w x) x := by
  refine ⟨⟨rfl,rfl,rfl⟩,?_,rfl,rfl,rfl,fun _ _ => rfl⟩
  intro r
  change (x.reg (regAt (gnum r))).toNat = _
  rw [regAt_num]

theorem Sync.get (h : Sync w a x) (valid : gnum (regAt n) = n) :
    a.r n = (x.reg (regAt n)).toNat := by
  rw [← h.reg,valid]

theorem Sync.set (h : Sync w a x) (r : Gpr) (eq : v = u.toNat) :
    Sync w (a.set (gnum r) v) (x.set r u) := by
  refine ⟨⟨h.iso.user,h.iso.keys,h.iso.pages⟩,?_,h.cf,h.zf,h.df,h.ram⟩
  intro s
  rw [Backend.X64.set_r,State.set]
  by_cases same : s = r
  · subst s; simpa only [ite_true] using eq
  have diff : gnum s ≠ gnum r := fun p => same (by rw [← regAt_num s,p,regAt_num])
  simpa only [ite_eq_right diff,ite_eq_right same] using h.reg s

theorem Sync.setNat (h : Sync w a x) (r : Gpr) (lt : v < 2^64) :
    Sync w (a.set (gnum r) v) (x.set r (UInt64.ofNat v)) :=
  h.set r (Nat.mod_eq_of_lt lt).symm

theorem Sync.setNum (h : Sync w a x) (valid : gnum (regAt n) = n) (eq : v = u.toNat) :
    Sync w (a.set n v) (x.set (regAt n) u) := by
  have hx := h.set (regAt n) eq
  rwa [valid] at hx

theorem Sync.flags (h : Sync w a x) (cf zf : Bool) :
    Sync w {a with cf,zf} (x.setFlags cf zf) :=
  ⟨h.iso,h.reg,rfl,rfl,h.df,h.ram⟩

theorem Sync.cmp (h : Sync w a x) (i j : Nat) :
    Sync w (LinuxPack.flags a i j) (CheckedIO.cmp x i j) := h.flags _ _

theorem Sync.taken (h : Sync w a x) (c : LinuxPack.Cond) :
    LinuxPack.taken a c = CheckedIO.taken x c := by
  cases c <;> simp [LinuxPack.taken,CheckedIO.taken,h.cf,h.zf]

theorem Sync.advance (h : Sync w a x) (r : Gpr) (size : n ≤ 8) :
    LinuxPack.advance a (gnum r) n = (CheckedIO.advance x r (UInt64.ofNat n)).toNat := by
  have small : (UInt64.ofNat n).toNat = n := Nat.mod_eq_of_lt (by omega)
  rw [LinuxPack.advance,CheckedIO.advance,h.df,h.reg]
  split
  · rw [UInt64.toNat_sub,small,show 2^64-n+(x.reg r).toNat = (x.reg r).toNat+2^64-n by omega]
  · rw [UInt64.toNat_add,small]

theorem Sync.dec (h : Sync w a x) : LinuxPack.decRCX a = (x.reg .rcx-1).toNat := by
  have rcx : a.r 1 = (x.reg .rcx).toNat := h.reg .rcx
  rw [LinuxPack.decRCX,rcx]
  split
  · rename_i zero
    rw [show x.reg .rcx = 0 from UInt64.toNat_inj.mp zero]; rfl
  · rename_i nz
    have pos : (1 : UInt64) ≤ x.reg .rcx := by change 1 ≤ (x.reg .rcx).toNat; omega
    rw [UInt64.toNat_sub_of_le _ _ pos]; rfl

theorem zero (u : UInt64) : (u == 0) = decide (u.toNat = 0) := by
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq,decide_eq_true_eq,← UInt64.toNat_inj]; rfl

/-- Replay of a successful step must agree at the exact next PC and
preserve *every* physical byte outside host RAM, including private stack. -/
def Replay (w : Window) (x : State) (model : Option (Nat × XSt)) (physical : Option (Nat × State)) :=
  ∀ ⦃pc b⦄, model = some (pc,b) → ∃ y, physical = some (pc,y) ∧ Sync w b y ∧
    ∀ p, OffRAM w p → y.mem p = x.mem p

theorem Replay.ok {pc : Nat} (h : Sync w b y) (frame : ∀ p, OffRAM w p → y.mem p = x.mem p) :
    Replay w x (some (pc,b)) (some (pc,y)) := by
  intro j t eq
  cases eq
  exact ⟨y,rfl,h,frame⟩

theorem Replay.dry {pc : Nat} (h : Sync w b y) (same : y.mem = x.mem) :
    Replay w x (some (pc,b)) (some (pc,y)) :=
  Replay.ok h fun p _ => congrFun same p

theorem Replay.none {z} : Replay w x none z := by intro _ _ eq; contradiction

end FormLang.Stage2.HostPort.Pack
