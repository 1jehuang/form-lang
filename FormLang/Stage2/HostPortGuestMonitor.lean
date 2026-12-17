import FormLang.Stage2.HostPortGuestPrefix

/-!
# Arithmetic monitor along one relocated record

On every actual ADD the two operands are read from the same represented
Form state. Guarded accesses and the optional branch jump are split at
their fetched control transfer, so the arithmetic check covers the actual
executed opcodes, not just a static scan of a nominal slot.
-/
namespace FormLang.Stage2.HostPort.Replay
open Artifact (Bytes)
open LinuxExec LinuxSeed
open TermGuest (NoCarry)

variable {bs : Bytes} {w u : Window} {initial orig x y : State} {s : Isa.MSt}
  {ip a b c id start : Nat} {code : List Isa.Instr} {pc : Int} {i : Isa.Instr}

private theorem addition (block : Block bs ip (ops ip (.basic (.add a b c))))
    (hb : b ≤ 26) (hc : c ≤ 26) (old : Rel u orig s y) (new : Rel w initial s x)
    (clean : NoCarry bs u.env ip y) : Before bs w.env ip x 6 := by
  rw [ops] at block
  obtain ⟨v,oldReads,_,vb,vc,_⟩ := block.pair old hb hc
  obtain ⟨z,newReads,_,zb,zc,_⟩ := block.pair new hb hc
  have before : Before bs w.env ip x 2 := straight block rfl
  have add := block.tail.tail
  have check := clean oldReads add.head
  have eq : z.add.cf = false := by
    change decide ((v.reg .rax).toNat + (v.reg .rdx).toNat ≥ 2^64) = false at check
    change decide ((z.reg .rax).toNat + (z.reg .rdx).toNat ≥ 2^64) = false
    rw [zb,zc,← vb,← vc]; exact check
  have step : Steps bs w.env (ip+8) z (ip+11) z.add 1 := add.one rfl
  have safe : Before bs w.env (ip+8) z 1 := Before.one add.head (.inr eq)
  exact before.trans newReads (safe.trans step (straight (n := 3) add.tail rfl))

private theorem read (block : Block bs ip (ops ip (.basic (.ld a b))))
    (hb : b ≤ 26) (new : Rel w initial s x) (ok : s.regs b < guestWords) :
    Before bs w.env ip x 10 := by
  change Block bs ip (.loadA (bankDisp b) :: (List.replicate 4 .nop ++
    (guardOps ip ++ [.loadAt, .saveA (bankDisp a), .jmp8 10]))) at block
  obtain ⟨u,first,rel,eq,_⟩ := block.loadA new hb
  obtain ⟨pads,check⟩ := block.tail.nops w.env u
  obtain ⟨branch,tail⟩ := check.guard_ok rel eq ok
  have before : Before bs w.env ip x 7 := straight block rfl
  exact before.trans ((first.trans pads).trans branch) (straight (n := 3) tail rfl)

private theorem write (block : Block bs ip (ops ip (.basic (.st a b))))
    (ha : a ≤ 26) (hb : b ≤ 26) (new : Rel w initial s x) (ok : s.regs a < guestWords) :
    Before bs w.env ip x 6 := by
  change Block bs ip (.loadA (bankDisp a) :: .loadD (bankDisp b) ::
    (guardOps ip ++ [.storeAt,.jmp8 14])) at block
  obtain ⟨u,first,rel,eq,_,_⟩ := block.pair new ha hb
  obtain ⟨branch,tail⟩ := block.tail.tail.guard_ok rel eq ok
  have before : Before bs w.env ip x 4 := straight block rfl
  exact before.trans (first.trans branch) (straight (n := 2) tail rfl)

private theorem branch {d : Int} (block : Block bs ip (ops ip (.bz a d)))
    (ha : a ≤ 26) (new : Rel w initial s x) : Before bs w.env ip x (ticks s (.bz a d)) := by
  change Block bs ip (.loadA (bankDisp a) :: .testA ::
    (List.replicate 7 .nop ++ [.jz (branchDisp d),.jmp8 18])) at block
  have initial : Before bs w.env ip x 10 := straight block rfl
  rw [ticks]; split
  · exact initial
  rename_i ne
  obtain ⟨u,first,_,eq,_⟩ := block.loadA new ha
  have test : Steps bs w.env (ip+4) u (ip+7) u.test 1 := block.tail.one rfl
  obtain ⟨pads,tested⟩ := block.tail.tail.nops w.env u.test
  have zero : u.test.zf = true ↔ s.regs a = 0 := by
    simp only [State.test,State.setFlags,UInt64.and_self,beq_iff_eq]
    rw [← UInt64.toNat_inj,eq]; rfl
  have fall : Steps bs w.env (ip+14) u.test (ip+20) u.test 1 := by
    apply tested.one
    simp only [tick,Hardware.IntegerControl.taken,zero,ne,ite_false]; rfl
  exact initial.trans (((first.trans test).trans pads).trans fall) (straight (n := 1) tested.tail rfl)

theorem before_record (g : Guest bs id start code) (f : Isa.fetch code pc = some i)
    (old : Rel u orig s y) (new : Rel w initial s x) (ok : allowed s i = true)
    (clean : NoCarry bs u.env (place start pc) y) : Before bs w.env (place start pc) x (ticks s i) := by
  obtain ⟨support,_,_,_,_,block⟩ := g.fetched f
  cases i with
  | basic b =>
    cases b with
    | li | sub | fence => exact straight block rfl
    | add =>
      simp only [supported,decide_eq_true_eq] at support
      exact addition block support.2.1 support.2.2 old new clean
    | ld =>
      simp only [supported,allowed,decide_eq_true_eq] at support ok
      exact read block support.2 new ok
    | st =>
      simp only [supported,allowed,decide_eq_true_eq] at support ok
      rw [ticks,ite_eq_left ok]
      exact write block support.1 support.2 new ok
    | ldw | stw => contradiction
  | bz =>
    simp only [supported,decide_eq_true_eq] at support
    exact branch block support.1 new
  | jmp => exact straight block rfl

end FormLang.Stage2.HostPort.Replay
