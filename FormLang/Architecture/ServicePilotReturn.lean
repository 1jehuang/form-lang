import FormLang.Architecture.ServicePilotReset

/-! Project successful RETs to their stack and target, forward SCASQ to a
zero check, and STOSQ to aligned word writes. Assume ordinary successful
identity accesses, no interference, and valid return targets. The six POPs
use the native backend. Scratch registers and flags are not outputs. -/
namespace FormLang.Architecture.ServicePilotReturn
open Backend.X64 Backend.X64.Scrub Backend.X64.Scrub.Low ServicePilotReset
open Dispatch.Low (Hit Stable)

def bytes : ByteArray := ⟨#[
  0x48,0x83,0xc4,8,0xbf,0,0x70,0x10,0,0xb9,0,4,0,0,0x31,0xc0,
  0xf3,0x48,0xaf,0x75,0x70,0xbf,0x50,0xcf,0x10,0,0xb9,0x16,0,0,0,0xf3,
  0x48,0xab,0x48,0xc7,4,0x25,0,0x90,0x10,0,0,0,0,0,0x48,0x81,
  0x3c,0x25,0,0x70,0x11,0,0x81,0,0,0,0x75,8,0x48,0xff,4,0x25,
  0x18,0x70,0x11,0,0x4c,0x89,0xe0,0x4c,0x89,0xea,0x41,0x5f,0x41,0x5e,
  0x41,0x5d,0x41,0x5c,0x5b,0x5d,0xc3]⟩

def check (b : ByteArray) := b.extract 0x15a4 0x15f9 == bytes

def order := [15,14,13,12,3,5]

theorem linked {b : ByteArray} (ok : check b) :
    encodeAll (order.map .pop ++ [.ret]) = .ok ((b.extract 0x15a4 0x15f9).extract 74 85) := by
  rw [beq_iff_eq.mp ok]; rfl

def scan (y : XSt) := (List.range 1024).all fun i => y.m.mem (0x107000+8*i) == 0

def cleanup (m : Nat → Nat) (a : Nat) :=
  if a = 0x109000 ∨ (0x10cf50 ≤ a ∧ a < 0x10d000 ∧ a % 8 = 0) then 0
  else if a = 0x117018 ∧ m 0x117000 = 129 then (m a+1) % W64 else m a

def prepared (y : XSt) :=
  let z := ((y.set RSP (y.r RSP+16)).set 0 (y.r 12)).set 2 (y.r 13)
  {z with m := {z.m with mem := cleanup y.m.mem}}

def leave (z : XSt) := (z.m.mem (z.r RSP),z.set RSP (z.r RSP+8))

def finish (b : ByteArray) (y : XSt) : Option (Nat × XSt) :=
  if check b && !y.df && y.m.mem (y.r RSP) == 0x1005a4 && scan y then
    some (leave (execL (order.map .pop) (prepared y)))
  else none

theorem mismatch {b : ByteArray} {y : XSt} {i : Nat} (lt : i < 1024)
    (bad : y.m.mem (0x107000+8*i) ≠ 0) : finish b y = none := by
  have no : scan y = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    simp only [scan,List.all_eq_true,List.mem_range,beq_iff_eq] at h
    exact bad (h i lt)
  simp [finish,no]

structure Post (x z : XSt) : Prop where
  sp : z.r RSP = suspended x+56
  regs : ∀ k (hk : k < order.length), z.r order[k] = x.m.mem (suspended x+8*k)
  result : z.r 0 = x.m.mem (0x10cf50+112) ∧ z.r 2 = x.m.mem (0x10cf50+88)
  arena : ∀ a, 0x107000 ≤ a → a < 0x109000 → byte z a = 0
  frame : ∀ a, 0x10cf50 ≤ a → a < 0x10d000 → byte z a = 0
  dead : z.m.mem 0x109000 = 0

private theorem erased {x y z : XSt} (mem : z.m.mem = cleanup y.m.mem)
    (arena : ∀ a, 0x107000 ≤ a → a < 0x109000 → byte y a = 0)
    (sp : z.r RSP = suspended x+56)
    (regs : ∀ k (hk : k < order.length), z.r order[k] = x.m.mem (suspended x+8*k))
    (result : z.r 0 = x.m.mem (0x10cf50+112) ∧ z.r 2 = x.m.mem (0x10cf50+88)) : Post x z := by
  refine ⟨sp,regs,result,?_,?_,?_⟩
  · intro a lo hi
    have lt : cell a < 0x109000 := by unfold cell; omega
    unfold byte; rw [mem,cleanup,ite_eq_right (by omega),ite_eq_right (by omega)]
    exact arena a lo hi
  · intro a lo hi
    have inside : 0x10cf50 ≤ cell a ∧ cell a < 0x10d000 ∧ cell a % 8 = 0 := by unfold cell; omega
    simp [byte,mem,cleanup,inside,Isa.getB]
  · simp [mem,cleanup]

private theorem popped (t : XSt) (hits : ∀ k, k < 6 → Hit t.m (t.r RSP+8*k) false) :
    ∃ v, execL (order.map .pop) t = v ∧ v.r RSP = t.r RSP+48 ∧
    (∀ k (hk : k < order.length), v.r order[k] = t.m.mem (t.r RSP+8*k)) ∧
    (∀ q, q ≠ RSP → q ∉ order → v.r q = t.r q) ∧ v.m.mem = t.m.mem := by
  obtain ⟨p,r,o,m,_⟩ := Dispatch.Low.pops order t (by decide) (by decide) hits
  exact ⟨_,rfl,p,r,o,m⟩

private theorem restore {x y : XSt} {b : ByteArray} (ok : check b)
    (room : 0x117020+64 ≤ suspended x)
    (sp : y.r RSP = suspended x-16) (df : y.df = false)
    (ra : y.m.mem (y.r RSP) = 0x1005a4) (zero : scan y)
    (r12 : y.r 12 = x.m.mem (0x10cf50+112)) (r13 : y.r 13 = x.m.mem (0x10cf50+88))
    (arena : ∀ a, 0x107000 ≤ a → a < 0x109000 → byte y a = 0)
    (caller : ∀ a, suspended x ≤ a → y.m.mem a = x.m.mem a)
    (hits : ∀ k, k < 6 → Hit y.m (suspended x+8*k) false) :
    ∃ z, finish b y = some (x.m.mem (suspended x+48),z) ∧ Post x z := by
  let t := prepared y
  have ptr : t.r RSP = suspended x := by change y.r RSP+16 = _; omega
  have stack (d : Nat) : t.m.mem (suspended x+d) = x.m.mem (suspended x+d) := by
    change cleanup y.m.mem _ = _
    rw [cleanup,ite_eq_right (by omega),ite_eq_right (by omega),caller _ (by omega)]
  have pass : finish b y = some (leave (execL (order.map .pop) t)) := by
    exact ite_eq_left (by simp only [ok,df,ra,zero,beq_self_eq_true,Bool.not_false,Bool.and_self])
  obtain ⟨v,eq,p,reg,other,mem⟩ := popped t (by intro k hk; rw [ptr]; exact hits k hk)
  rw [eq] at pass
  have pos : v.r RSP = suspended x+48 := by rw [p,ptr]
  refine ⟨v.set RSP (v.r RSP+8),?_,?_⟩
  · have address : v.m.mem (v.r RSP) = x.m.mem (suspended x+48) := by
      rw [pos,mem,stack]
    rw [pass,leave,address]
  · refine erased (z := v.set RSP (v.r RSP+8)) (y := y) mem arena ?_ ?_ ?_
    · change v.r RSP+8 = _; rw [pos]
    · intro k hk
      have ne : order[k] ≠ RSP := (show ∀ q ∈ order, q ≠ RSP by decide) _ (List.getElem_mem hk)
      have e := reg k hk
      rw [ptr,stack] at e
      simpa only [XSt.set,XSt.r,X86.upd,ne,ite_false] using e
    · change v.r 0 = _ ∧ v.r 2 = _
      rw [other 0 (by decide) (by decide),other 2 (by decide) (by decide)]
      exact ⟨r12,r13⟩

theorem returns {b : ByteArray} (ok : check b) (resetOK : ServicePilotReset.check b)
    {x : XSt} (h : Ready x) (forward : x.df = false)
    (hits : ∀ k, k < 6 → Hit x.m (suspended x+8*k) false) :
    ∃ y z, XSteps reset 0 (enter x) 28 y 11283 ∧ fetchX reset 28 = some .ret ∧
      finish b y = some (x.m.mem (suspended x+48),z) ∧ Post x z := by
  obtain ⟨_,y,run,ret,sp,ra,r12,r13,arena,caller,r⟩ := ServicePilotReset.execute resetOK h
  obtain ⟨_,_,_,_,stable,df⟩ := enter_stack h
  have zero : scan y := by
    simp only [scan,List.all_eq_true,List.mem_range,beq_iff_eq]
    intro i hi
    rw [show 0x107000+8*i = 8*(first .a+i) by rw [Nat.mul_add]; rfl]
    exact r.clear i hi
  obtain ⟨z,done,post⟩ := restore ok h.room sp (r.df.trans (df.trans forward)) ra zero
    r12 r13 arena caller (fun k hk => (stable.trans r.stable).hit (hits k hk))
  exact ⟨y,z,run,ret,done,post⟩

end FormLang.Architecture.ServicePilotReturn
