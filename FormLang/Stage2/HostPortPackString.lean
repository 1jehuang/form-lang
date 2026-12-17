import FormLang.Stage2.HostPortPackAccess

/-! The memory operands of the dispatcher and both string loops. REP
MOVSQ performs a read *and* a write per step unless RCX was already zero.
The read value is obtained from the translated bytes in the current
state. Neither the data nor the loop length is an input to the replay. -/
namespace FormLang.Stage2.HostPort.Pack
open Backend.X64 (XSt gnum)
open LinuxExec (State)
open Hardware MemoryAccess

variable {w : Window} {a : XSt} {x : State} {pc len k d base : Nat}

theorem Sync.load (h : Sync w a x) (hd : gnum (regAt d) = d) (hb : gnum (regAt base) = base)
    (disp : Nat) : Replay w x (LinuxPack.tick (.load d base disp) pc len a)
      (tick w.env pc len x (.load d base disp)) := by
  have actual : tick w.env pc len x (.load d base disp) = (do
      let p := (x.reg (regAt base) + UInt64.ofNat disp).toNat
      let v ← (MemoryAccess.load w.env x.mem p 8).toOption
      return (pc+len,x.set (regAt d) (UInt64.ofNat v))) := rfl
  rw [LinuxPack.tick,actual]
  cases rd : LinuxPack.read a (a.r base+disp) 8 with
  | none => exact Replay.none
  | some pair =>
    obtain ⟨v,b⟩ := pair
    obtain ⟨read,post,lt,room⟩ := h.read (by decide) rd
    have ea : (x.reg (regAt base) + UInt64.ofNat disp).toNat = a.r base+disp := by
      rw [h.get hb] at room ⊢
      rw [UInt64.toNat_add,show (UInt64.ofNat disp).toNat = disp from Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt room]
    simp only [ea,read]
    have small : v = (UInt64.ofNat v).toNat := (Nat.mod_eq_of_lt lt).symm
    exact Replay.dry (post.setNum hd small) rfl

theorem Sync.movzx (h : Sync w a x) : Replay w x (LinuxPack.tick .movzxByte pc len a)
    (tick w.env pc len x .movzxByte) := by
  have rsi : a.r 6 = (x.reg .rsi).toNat := h.reg .rsi
  rw [LinuxPack.tick,tick,← rsi]
  cases rd : LinuxPack.read a (a.r 6) 1 with
  | none => exact Replay.none
  | some pair =>
    obtain ⟨v,b⟩ := pair
    obtain ⟨read,post,lt,_⟩ := h.read (by decide) rd
    rw [read]
    exact Replay.dry (post.setNat .rax lt) rfl

theorem Sync.lods (h : Sync w a x) (pos : 0 < k) (size : k ≤ 8) :
    Replay w x (LinuxPack.tick (.lods k) pc len a) (tick w.env pc len x (.lods k)) := by
  have rsi : a.r 6 = (x.reg .rsi).toNat := h.reg .rsi
  rw [LinuxPack.tick,tick,← rsi]
  cases rd : LinuxPack.read a (a.r 6) k with
  | none => exact Replay.none
  | some pair =>
    obtain ⟨v,b⟩ := pair
    obtain ⟨read,post,lt,_⟩ := h.read pos rd
    rw [read]
    exact Replay.dry ((post.setNat .rax lt).set .rsi (h.advance .rsi size)) rfl

theorem Sync.stos (h : Sync w a x) (pos : 0 < k) (size : k ≤ 8) :
    Replay w x (LinuxPack.tick (.stos k) pc len a) (tick w.env pc len x (.stos k)) := by
  have rdi : a.r 7 = (x.reg .rdi).toNat := h.reg .rdi
  have rax : a.r 0 = (x.reg .rax).toNat := h.reg .rax
  rw [LinuxPack.tick,tick,← rdi,← rax]
  cases wr : LinuxPack.write a (a.r 7) k (a.r 0) with
  | none => exact Replay.none
  | some b =>
    obtain ⟨m,store,post,frame⟩ := h.write pos wr
    rw [store]
    exact Replay.ok (post.set .rdi (h.advance .rdi size)) frame

theorem Sync.rep (h : Sync w a x) : Replay w x (LinuxPack.tick .repMovsq pc len a)
    (tick w.env pc len x .repMovsq) := by
  have rcx : a.r 1 = (x.reg .rcx).toNat := h.reg .rcx
  have rsi : a.r 6 = (x.reg .rsi).toNat := h.reg .rsi
  have rdi : a.r 7 = (x.reg .rdi).toNat := h.reg .rdi
  rw [LinuxPack.tick,tick,zero,← rcx]
  simp only [decide_eq_true_eq]
  by_cases done : a.r 1 = 0
  · rw [ite_eq_left done,ite_eq_left done]
    exact Replay.dry h rfl
  rw [ite_eq_right done,ite_eq_right done,← rsi,← rdi]
  cases rd : LinuxPack.read a (a.r 6) 8 with
  | none => exact Replay.none
  | some pair =>
    obtain ⟨v,b⟩ := pair
    obtain ⟨read,mid,_,_⟩ := h.read (by decide) rd
    rw [read]
    simp only [Except.toOption,Bind.bind,Option.bind]
    cases wr : LinuxPack.write b (a.r 7) 8 v with
    | none => exact Replay.none
    | some c =>
      obtain ⟨m,store,post,frame⟩ := mid.write (by decide) wr
      simp only [store,zero,← h.dec,decide_eq_true_eq]
      have src := post.set .rsi (h.advance .rsi (n := 8) (by decide))
      have dst := src.set .rdi (h.advance .rdi (n := 8) (by decide))
      exact Replay.ok (dst.set .rcx h.dec) frame

end FormLang.Stage2.HostPort.Pack
