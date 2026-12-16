import FormLang.Stage2.SimdGuestWindow

/-!
# Host-side execution paths for slot 37

The register bank has the ordinary `invoke` layout. R14 and R15 do not:
the guest limit is a stronger bound on the SIMD addresses than the actual
host CMP requires. All paths below run the ordinary LinuxExec decoder,
physical loads and stores, flag updates, relative jumps and near RET.
-/
namespace FormLang.Stage2.SimdGuest.Host
open Artifact (Bytes)
open Hardware MemoryAccess LinuxSeed
open LinuxExec (State Block Op Steps tick place ops bank bankDisp returnIP)

variable {bs : Bytes} {w : Window} {initial x y : State} {s t : Isa.MSt}
  {ip j k n m : Nat} {rest : List Op} {a b c : Nat}

def Reaches (bs : Bytes) (w : Window) (initial : State) (ip : Nat) (x : State)
    (j : Nat) (t : Isa.MSt) (n : Nat) :=
  ∃ y, Steps bs w.env ip x j y n ∧ Rel w initial t y

theorem Reaches.pre (last : Reaches bs w initial j y k t n) (first : Steps bs w.env ip x j y m) :
    Reaches bs w initial ip x k t (m+n) := by
  obtain ⟨z,path,rel⟩ := last
  exact ⟨z,first.trans path,rel⟩

private theorem readA (code : Block bs ip (.loadA (bankDisp a) :: rest))
    (rel : Rel w initial s x) (ha : a ≤ 26) :
    ∃ y, Steps bs w.env ip x (ip+4) y 1 ∧ Rel w initial s y ∧ (y.reg .rax).toNat = s.regs a :=
  ⟨_,code.one (LinuxExec.tick_loadA (rel.read ha)),rel.setA _,Nat.mod_eq_of_lt (rel.word ha)⟩

theorem pair (code : Block bs ip (.loadA (bankDisp a) :: .loadD (bankDisp b) :: rest))
    (rel : Rel w initial s x) (ha : a ≤ 26) (hb : b ≤ 26) :
    ∃ y, Steps bs w.env ip x (ip+8) y 2 ∧ Rel w initial s y ∧
      (y.reg .rax).toNat = s.regs a ∧ (y.reg .rdx).toNat = s.regs b := by
  obtain ⟨u,first,h,eq⟩ := readA code rel ha
  exact ⟨_,first.trans (code.tail.one (LinuxExec.tick_loadD (h.read hb))),h.setD _,eq,
    Nat.mod_eq_of_lt (h.word hb)⟩

private theorem save {d : UInt8} (code : Block bs ip (.saveA (bankDisp a) :: .jmp8 d :: rest))
    (rel : Rel w initial s x) (ha : a ≤ 26) (small : d.toNat < 128) :
    Reaches bs w initial ip x (ip+6+d.toNat)
      {s with regs := Isa.upd s.regs a (x.reg .rax).toNat} 2 := by
  have op := w.stored (.reg ha) x.mem (x.reg .rax).toNat
  rw [← rel.address ha] at op
  refine ⟨_, (code.one (LinuxExec.tick_saveA op)).trans (code.tail.skip small _ _), ?_⟩
  rw [rel.address ha]; exact rel.save ha _

theorem literal {v : Nat} (code : Block bs ip (ops ip (.basic (.li a v))))
    (rel : Rel w initial s x) (ha : a ≤ 26) (hv : v < 2^64) :
    Reaches bs w initial ip x (ip+40) (Isa.execB (.li a v) s) 13 := by
  let val := UInt64.ofNat v
  change Block bs ip (List.replicate 6 .nop ++ .movabs val ::
    (List.replicate 4 .nop ++ [.saveA (bankDisp a), .jmp8 14])) at code
  obtain ⟨before,h⟩ := code.nops w.env x
  have lit : Steps bs w.env (ip+6) x (ip+16) (x.set .rax val) 1 := h.one rfl
  obtain ⟨after,h⟩ := h.tail.nops w.env (x.set .rax val)
  have put := save h (rel.setA val) ha (by decide)
  rw [show ((x.set .rax val).reg .rax).toNat = v from Nat.mod_eq_of_lt hv] at put
  exact put.pre ((before.trans lit).trans after)

/-- ADD is a real wrapping x86 operation. We require a bound on its inputs
only when transferring a particular unbounded ISA step. -/
theorem add (code : Block bs ip (ops ip (.basic (.add a b c))))
    (rel : Rel w initial s x) (ha : a ≤ 26) (hb : b ≤ 26) (hc : c ≤ 26)
    (safe : s.regs b + s.regs c < 2^64) :
    Reaches bs w initial ip x (ip+40) (Isa.execB (.add a b c) s) 6 := by
  rw [ops] at code
  obtain ⟨u,reads,h,ra,rd⟩ := pair code rel hb hc
  have math : Steps bs w.env (ip+8) u (ip+12) u.add 2 :=
    .step code.tail.tail.head rfl (.step code.tail.tail.tail.head rfl .refl)
  have hw : Rel w initial s u.add := h.scratch rfl rfl fun _ ne _ => ite_eq_right ne
  have put := save code.tail.tail.tail.tail hw ha (by decide)
  rw [State.add_value, ra, rd,Nat.mod_eq_of_lt safe] at put
  exact put.pre (reads.trans math)

/-- SUB/SBB intentionally wrap on borrow. NOT/AND retain exactly the
truncated difference. In particular there is no no-borrow hypothesis. -/
theorem sub (code : Block bs ip (ops ip (.basic (.sub a b c))))
    (rel : Rel w initial s x) (ha : a ≤ 26) (hb : b ≤ 26) (hc : c ≤ 26) :
    Reaches bs w initial ip x (ip+40) (Isa.execB (.sub a b c) s) 8 := by
  rw [ops] at code
  obtain ⟨u,reads,h,ra,rd⟩ := pair code rel hb hc
  have op := code.tail.tail
  have math : Steps bs w.env (ip+8) u (ip+20) u.sub.sbb.invert.mask 4 :=
    .step op.head rfl (.step op.tail.head rfl (.step op.tail.tail.head rfl
      (.step op.tail.tail.tail.head rfl .refl)))
  have hw : Rel w initial s u.sub.sbb.invert.mask := by
    refine h.scratch rfl rfl ?_
    intro q qa qd
    simp [State.mask, State.invert, State.sbb, State.sub, State.setFlags, State.set, qa, qd]
  have put := save op.tail.tail.tail.tail hw ha (by decide)
  rw [State.sub_value, ra, rd] at put
  exact put.pre (reads.trans math)

theorem guard (code : Block bs (ip+8) (LinuxExec.guardOps ip ++ rest))
    (h : Rel w initial s x) (eq : (x.reg .rax).toNat = a) (ok : a < guestWords) :
    Steps bs w.env (ip+8) x (ip+20) x.cmp 2 ∧ Block bs (ip+20) rest ∧ Rel w initial s x.cmp := by
  have good : x.cmp.cf = true := by
    simp only [State.cmp, State.setFlags, decide_eq_true_eq, eq, h.limit]
    exact Nat.lt_trans ok (by decide : guestWords < hostWords)
  change Block bs (ip+8) (.cmpALimit :: .jb 7 :: .nop :: .nop :: .jmp (LinuxExec.badDisp ip) :: rest) at code
  refine ⟨.step code.head rfl (code.tail.one ?_), code.tail.tail.tail.tail.tail,
    h.scratch rfl rfl (fun _ _ _ => rfl)⟩
  simp only [tick, IntegerControl.taken, good, ite_true]
  apply LinuxExec.jump_eq
  change ((ip+13 : Nat) : Int) + 7 = _
  omega

theorem loadWord (code : Block bs ip (ops ip (.basic (.ld a b))))
    (rel : Rel w initial s x) (ha : a ≤ 26) (hb : b ≤ 26) (ok : s.regs b < guestWords) :
    Reaches bs w initial ip x (ip+40) (Isa.execB (.ld a b) s) 10 := by
  change Block bs ip (.loadA (bankDisp b) :: (List.replicate 4 .nop ++
    (LinuxExec.guardOps ip ++ [.loadAt, .saveA (bankDisp a), .jmp8 10]))) at code
  obtain ⟨u,loadA,h,eq⟩ := readA code rel hb
  obtain ⟨nops,check⟩ := code.tail.nops w.env u
  obtain ⟨tested,tail,hw⟩ := guard check h eq ok
  have read : load w.env u.cmp.mem u.cmp.sib 8 = .ok (s.mem (s.regs b)) := by
    rw [hw.index eq ok, load, w.lowRead _ ok, ← hw.ram _ ok]; rfl
  let v := UInt64.ofNat (s.mem (s.regs b))
  have mov := tail.one (LinuxExec.tick_loadAt read)
  have put := save tail.tail (hw.setA v) ha (by decide)
  rw [show ((u.cmp.set .rax v).reg .rax).toNat = s.mem (s.regs b) from
    Nat.mod_eq_of_lt (hw.mword ok)] at put
  exact put.pre (((loadA.trans nops).trans tested).trans mov)

variable {start : Nat} {pc d : Int}

theorem branch (code : Block bs (place start pc) (ops (place start pc) (.bz a d)))
    (rel : Rel w initial s x) (ha : a ≤ 26) (ok : d.natAbs ≤ 131072)
    (lo : 0 ≤ pc) (target : 0 ≤ pc+d) :
    Reaches bs w initial (place start pc) x
      (place start (if s.regs a = 0 then pc+d else pc+1)) s (if s.regs a = 0 then 10 else 11) := by
  let base := place start pc
  change Block bs base (.loadA (bankDisp a) :: .testA ::
    (List.replicate 7 .nop ++ [.jz (LinuxExec.branchDisp d),.jmp8 18])) at code
  obtain ⟨u,read,h,ra⟩ := readA code rel ha
  have test : Steps bs w.env (base+4) u (base+7) u.test 1 := code.tail.one rfl
  have hw : Rel w initial s u.test := h.scratch rfl rfl fun _ _ _ => rfl
  obtain ⟨nops,op⟩ := code.tail.tail.nops w.env u.test
  have before := (read.trans test).trans nops
  have zero : u.test.zf = true ↔ s.regs a = 0 := by
    simp only [State.test, State.setFlags, UInt64.and_self, beq_iff_eq]
    rw [← UInt64.toNat_inj,ra]; rfl
  split
  · rename_i taken
    refine ⟨_,before.trans (op.one ?_),hw⟩
    simp only [tick, IntegerControl.taken, zero.mpr taken, ite_true]
    exact LinuxExec.relocated ok lo target start _
  · rename_i fall
    rw [LinuxExec.place_next start lo]
    have no : Steps bs w.env (base+14) u.test (base+20) u.test 1 := by
      apply op.one
      simp only [tick, IntegerControl.taken, zero, fall, ite_false]; rfl
    exact ⟨_,(before.trans no).trans (op.tail.skip (by decide) _ _),hw⟩

/-- Decode and pop the caller-provided word, not a stipulated transfer. -/
theorem ret (code : Block bs ip [.ret]) (h : Entry w x) :
    Steps bs w.env ip x returnIP (x.set .rsp (x.reg .rsp + 8)) 1 := by
  apply code.one
  have stack : load w.env x.mem (x.reg .rsp).toNat 8 = .ok (imageBase + returnIP) := by
    rw [h.sp, w.loaded (.inr rfl), h.ret]
  have pop : SysVLeaf.finish (x.sys ip) (x.reg .rax) (UInt64.ofNat (imageBase + returnIP)) =
      (x.set .rsp (x.reg .rsp + 8)).sys returnIP := by
    unfold SysVLeaf.finish State.sys
    congr 1
    funext r; cases r <;> rfl
  have back : X86Leaf.returnValue w.env x.mem (x.sys ip) (x.reg .rax) =
      .ok ((x.set .rsp (x.reg .rsp + 8)).sys returnIP) := by
    rw [← pop, X86Leaf.returnValue]
    change load w.env x.mem ((x.sys ip).reg .rsp).toNat 8 = _ at stack
    rw [stack]; rfl
  have rip : (UInt64.ofNat (imageBase + returnIP)).toNat = imageBase + returnIP := by decide
  simp only [tick, back]
  simp only [Except.toOption, Bind.bind, Option.bind, State.sys, rip,
    Nat.le_add_right, ite_true, Nat.add_sub_cancel_left]
  rfl

end FormLang.Stage2.SimdGuest.Host
