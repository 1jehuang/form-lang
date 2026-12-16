import FormLang.Stage2.LinuxExecMemory
import FormLang.Stage2.AffineGuestMachine

/-! Straight-line runs and relative control paths. The Form observation is
`AffineGuest.act`: wrapping ADD, truncating SUB and otherwise `Isa.execB`.
Names of source operands may coincide. Reads precede destination writes. -/
namespace FormLang.Stage2.LinuxExec
open Artifact (Bytes)
open Hardware MemoryAccess LinuxSeed
open AffineGuest (act)

/-- The final Form state is witnessed by a run of individual fetched x86
instructions. `n` counts x86 instructions, including executed padding NOPs. -/
def Reaches (bs : Bytes) (w : Window) (initial : State) (ip : Nat) (x : State)
    (j : Nat) (t : Isa.MSt) (n : Nat) :=
  ∃ y, Steps bs w.env ip x j y n ∧ Rel w initial t y

def Reject (bs : Bytes) (w : Window) (initial : State) (ip : Nat) (x : State)
    (s : Isa.MSt) (n : Nat) :=
  ∃ y, Steps bs w.env ip x 0x16d y n ∧ Rel w initial s y ∧ y.mem = x.mem

variable {bs : Bytes} {w : Window} {initial x y : State} {s t : Isa.MSt}
  {ip j k n m : Nat} {rest : List Op} {a b c : Nat}

theorem Reaches.pre (last : Reaches bs w initial j y k t n) (first : Steps bs w.env ip x j y m) :
    Reaches bs w initial ip x k t (m+n) := by
  obtain ⟨z, run, rel⟩ := last
  exact ⟨z,first.trans run,rel⟩

theorem Block.skip {d : UInt8} (code : Block bs ip (.jmp8 d :: rest)) (ok : d.toNat < 128)
    (e : Env) (x : State) : Steps bs e ip x (ip+2+d.toNat) x 1 := by
  apply code.one
  apply jump_eq
  change ((ip+2 : Nat) : Int) + signed8 d = _
  simp [signed8, ok]

theorem Block.loadA (code : Block bs ip (.loadA (bankDisp a) :: rest))
    (rel : Rel w initial s x) (ha : a ≤ 26) :
    ∃ y, Steps bs w.env ip x (ip+4) y 1 ∧ Rel w initial s y ∧
      (y.reg .rax).toNat = s.regs a ∧ y.mem = x.mem := by
  refine ⟨_,code.one (tick_loadA (rel.read ha)),rel.setA _,?_,rfl⟩
  exact Nat.mod_eq_of_lt (rel.word ha)

theorem Block.pair (code : Block bs ip (.loadA (bankDisp a) :: .loadD (bankDisp b) :: rest))
    (rel : Rel w initial s x) (ha : a ≤ 26) (hb : b ≤ 26) :
    ∃ y, Steps bs w.env ip x (ip+8) y 2 ∧ Rel w initial s y ∧
      (y.reg .rax).toNat = s.regs a ∧ (y.reg .rdx).toNat = s.regs b ∧ y.mem = x.mem := by
  obtain ⟨u,first,h,eq,mem⟩ := code.loadA rel ha
  exact ⟨_,first.trans (code.tail.one (tick_loadD (h.read hb))),h.setD _,eq,
    Nat.mod_eq_of_lt (h.word hb),mem⟩

theorem Block.save {d : UInt8} (code : Block bs ip (.saveA (bankDisp a) :: .jmp8 d :: rest))
    (rel : Rel w initial s x) (ha : a ≤ 26) (small : d.toNat < 128) :
    Reaches bs w initial ip x (ip+6+d.toNat)
      {s with regs := Isa.upd s.regs a (x.reg .rax).toNat} 2 := by
  have op := w.stored (.reg ha) x.mem (x.reg .rax).toNat
  rw [← rel.address ha] at op
  refine ⟨_, (code.one (tick_saveA op)).trans (code.tail.skip small _ _), ?_⟩
  rw [rel.address ha]
  exact rel.save ha _

theorem Block.literal {v : Nat} (code : Block bs ip (ops ip (.basic (.li a v))))
    (rel : Rel w initial s x) (ha : a ≤ 26) (hv : v < 2^64) :
    Reaches bs w initial ip x (ip+40) (act (.li a v) s) 13 := by
  let val := UInt64.ofNat v
  change Block bs ip (List.replicate 6 .nop ++ .movabs val ::
    (List.replicate 4 .nop ++ [.saveA (bankDisp a), .jmp8 14])) at code
  obtain ⟨before,h⟩ := code.nops w.env x
  have lit : Steps bs w.env (ip+6) x (ip+16) (x.set .rax val) 1 := h.one rfl
  obtain ⟨after,h⟩ := h.tail.nops w.env (x.set .rax val)
  have put := h.save (rel.setA val) ha (by decide)
  rw [show ((x.set .rax val).reg .rax).toNat = v from Nat.mod_eq_of_lt hv] at put
  exact put.pre ((before.trans lit).trans after)

theorem Block.add (code : Block bs ip (ops ip (.basic (.add a b c))))
    (rel : Rel w initial s x) (ha : a ≤ 26) (hb : b ≤ 26) (hc : c ≤ 26) :
    Reaches bs w initial ip x (ip+40) (act (.add a b c) s) 6 := by
  rw [ops] at code
  obtain ⟨u, reads, h, ra, rd, _⟩ := code.pair rel hb hc
  have math : Steps bs w.env (ip+8) u (ip+12) u.add 2 :=
    .step code.tail.tail.head rfl (.step code.tail.tail.tail.head rfl .refl)
  have hw : Rel w initial s u.add := h.scratch rfl rfl fun _ ne _ => ite_eq_right ne
  have put := code.tail.tail.tail.tail.save hw ha (by decide)
  rw [State.add_value, ra, rd] at put
  exact put.pre (reads.trans math)

theorem Block.sub (code : Block bs ip (ops ip (.basic (.sub a b c))))
    (rel : Rel w initial s x) (ha : a ≤ 26) (hb : b ≤ 26) (hc : c ≤ 26) :
    Reaches bs w initial ip x (ip+40) (act (.sub a b c) s) 8 := by
  rw [ops] at code
  obtain ⟨u, reads, h, ra, rd, _⟩ := code.pair rel hb hc
  have op := code.tail.tail
  have math : Steps bs w.env (ip+8) u (ip+20) u.sub.sbb.invert.mask 4 :=
    .step op.head rfl (.step op.tail.head rfl (.step op.tail.tail.head rfl
      (.step op.tail.tail.tail.head rfl .refl)))
  have hw : Rel w initial s u.sub.sbb.invert.mask := by
    refine h.scratch rfl rfl ?_
    intro q qa qd
    simp [State.mask, State.invert, State.sbb, State.sub, State.setFlags, State.set, qa, qd]
  have put := op.tail.tail.tail.tail.save hw ha (by decide)
  rw [State.sub_value, ra, rd] at put
  exact put.pre (reads.trans math)

theorem Block.fence (code : Block bs ip (ops ip (.basic .fence))) (rel : Rel w initial s x) :
    Reaches bs w initial ip x (ip+40) s 2 := by
  rw [ops] at code
  exact ⟨x,.step code.head rfl (code.tail.skip (by decide) _ _),rel⟩

/-- Translate a Form instruction index to the beginning of its 40-byte slot.
At `pc = length` this is the RET, including for a taken branch to the end. -/
def place (start : Nat) (pc : Int) := start + 40*pc.toNat

theorem place_next (start : Nat) {pc : Int} (h : 0 ≤ pc) :
    place start (pc+1) = place start pc + 40 := by unfold place; omega

variable {start : Nat} {pc d : Int}

theorem relocated (ok : d.natAbs ≤ 131072) (lo : 0 ≤ pc) (target : 0 ≤ pc+d)
    (start : Nat) (x : State) :
    jump (place start pc + 20) (signed32 (branchDisp d)) x = some (place start (pc+d),x) := by
  obtain ⟨size, eq⟩ := relative_target ok (place start pc)
  apply jump_eq
  rw [signed32, branchDisp, UInt32.toNat_ofNat', Nat.mod_eq_of_lt size]
  change ((place start pc + 20 : Nat) : Int) + signed (relative d) = _
  unfold place at *; omega

theorem Block.jmp (code : Block bs (place start pc) (ops (place start pc) (.jmp d)))
    (rel : Rel w initial s x) (ok : d.natAbs ≤ 131072) (lo : 0 ≤ pc) (target : 0 ≤ pc+d) :
    Reaches bs w initial (place start pc) x (place start (pc+d)) s 16 := by
  rw [ops] at code
  obtain ⟨before,h⟩ := code.nops w.env x
  exact ⟨x,before.trans (h.one (relocated ok lo target start x)),rel⟩

theorem Block.bz (code : Block bs (place start pc) (ops (place start pc) (.bz a d)))
    (rel : Rel w initial s x) (ha : a ≤ 26) (ok : d.natAbs ≤ 131072)
    (lo : 0 ≤ pc) (target : 0 ≤ pc+d) :
    Reaches bs w initial (place start pc) x
      (place start (if s.regs a = 0 then pc+d else pc+1)) s (if s.regs a = 0 then 10 else 11) := by
  let base := place start pc
  change Block bs base (.loadA (bankDisp a) :: .testA ::
    (List.replicate 7 .nop ++ [.jz (branchDisp d),.jmp8 18])) at code
  obtain ⟨u, load, h, ra, _⟩ := code.loadA rel ha
  have test : Steps bs w.env (base+4) u (base+7) u.test 1 := code.tail.one rfl
  have hw : Rel w initial s u.test := h.scratch rfl rfl fun _ _ _ => rfl
  obtain ⟨nops, branch⟩ := code.tail.tail.nops w.env u.test
  have before := (load.trans test).trans nops
  have zero : u.test.zf = true ↔ s.regs a = 0 := by
    simp only [State.test, State.setFlags, UInt64.and_self, beq_iff_eq]
    rw [← UInt64.toNat_inj,ra]; rfl
  split
  · rename_i taken
    refine ⟨_,before.trans (branch.one ?_),hw⟩
    simp only [tick, IntegerControl.taken, zero.mpr taken, ite_true]
    exact relocated ok lo target start _
  · rename_i fall
    rw [place_next start lo]
    have no : Steps bs w.env (base+14) u.test (base+20) u.test 1 := by
      apply branch.one
      simp only [tick, IntegerControl.taken, zero, fall, ite_false]; rfl
    exact ⟨_,(before.trans no).trans (branch.tail.skip (by decide) _ _),hw⟩

end FormLang.Stage2.LinuxExec
