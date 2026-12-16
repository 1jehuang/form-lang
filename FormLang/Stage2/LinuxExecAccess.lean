import FormLang.Stage2.LinuxExecPaths

/-! The unsigned CMP precedes the indexed MOV. A rejected address takes the
actual relocated JMP followed by the launcher's exit(125) request, without
executing either SIB instruction. In particular a huge address cannot pass
by wrapping during scaling. -/
namespace FormLang.Stage2.LinuxExec
open Artifact (Bytes)
open Hardware MemoryAccess LinuxSeed

variable {bs : Bytes} {w : Window} {initial x : State} {s : Isa.MSt}
  {ip a b : Nat} {rest : List Op}

private theorem compare (h : Rel w initial s x) (eq : (x.reg .rax).toNat = a) :
    x.cmp.cf = true ↔ a < guestWords := by
  simp only [State.cmp, State.setFlags, decide_eq_true_eq, eq, h.limit]

private theorem cmp_rel (h : Rel w initial s x) : Rel w initial s x.cmp :=
  h.scratch rfl rfl fun _ _ _ => rfl

theorem Block.guard_ok (code : Block bs (ip+8) (guardOps ip ++ rest))
    (h : Rel w initial s x) (eq : (x.reg .rax).toNat = a) (ok : a < guestWords) :
    Steps bs w.env (ip+8) x (ip+20) x.cmp 2 ∧ Block bs (ip+20) rest := by
  change Block bs (ip+8) (.cmpALimit :: .jb 7 :: .nop :: .nop :: .jmp (badDisp ip) :: rest) at code
  refine ⟨.step code.head rfl (code.tail.one ?_), code.tail.tail.tail.tail.tail⟩
  simp only [tick, IntegerControl.taken, (compare h eq).mpr ok, ite_true]
  apply jump_eq
  change ((ip+13 : Nat) : Int) + 7 = _
  omega

theorem bad_target (lo : 2560 ≤ ip) (hi : ip < 6400000) (x : State) :
    jump (ip+20) (signed32 (badDisp ip)) x = some (0x16d,x) := by
  apply jump_eq
  rw [signed32, badDisp, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega :
    4294967296 + 365 - ip - 20 < 2^32)]
  unfold Backend.X64.s32
  split <;> omega

theorem Block.guard_bad (code : Block bs (ip+8) (guardOps ip ++ rest))
    (lo : 2560 ≤ ip) (hi : ip < 6400000) (h : Rel w initial s x)
    (eq : (x.reg .rax).toNat = a) (bad : ¬ a < guestWords) :
    Steps bs w.env (ip+8) x 0x16d x.cmp 5 := by
  change Block bs (ip+8) (.cmpALimit :: .jb 7 :: .nop :: .nop :: .jmp (badDisp ip) :: rest) at code
  have no : Steps bs w.env (ip+11) x.cmp (ip+13) x.cmp 1 := by
    apply code.tail.one
    simp only [tick, IntegerControl.taken, compare h eq, bad, ite_false]; rfl
  have skip := code.tail.tail
  have leave : Steps bs w.env (ip+13) x.cmp 0x16d x.cmp 3 :=
    .step skip.head rfl (.step skip.tail.head rfl (skip.tail.tail.one (bad_target lo hi _)))
  exact .step code.head rfl (no.trans leave)

/-- A load consumes ten instructions on *either* path to the next slot
or to `bad`. Only the good path writes back to the register bank. -/
theorem Block.ld (code : Block bs ip (ops ip (.basic (.ld a b))))
    (lo : 2560 ≤ ip) (hi : ip < 6400000) (rel : Rel w initial s x) (ha : a ≤ 26) (hb : b ≤ 26) :
    if s.regs b < guestWords then
      Reaches bs w initial ip x (ip+40) (Isa.execB (.ld a b) s) 10
    else Reject bs w initial ip x s 10 := by
  change Block bs ip (.loadA (bankDisp b) :: (List.replicate 4 .nop ++
    (guardOps ip ++ [.loadAt, .saveA (bankDisp a), .jmp8 10]))) at code
  obtain ⟨u,loadA,h,eq,mem⟩ := code.loadA rel hb
  obtain ⟨nops,check⟩ := code.tail.nops w.env u
  have before := loadA.trans nops
  split
  · rename_i ok
    obtain ⟨tested,tail⟩ := check.guard_ok h eq ok
    have hw := cmp_rel h
    have read : load w.env u.cmp.mem u.cmp.sib 8 = .ok (s.mem (s.regs b)) := by
      rw [hw.index eq ok, w.loaded (.inl (.ram ok)), hw.ram _ ok]
    let v := UInt64.ofNat (s.mem (s.regs b))
    have mov := tail.one (tick_loadAt read)
    have save := tail.tail.save (hw.setA v) ha (by decide)
    rw [show ((u.cmp.set .rax v).reg .rax).toNat = s.mem (s.regs b) from
      Nat.mod_eq_of_lt (hw.mword ok)] at save
    exact save.pre ((before.trans tested).trans mov)
  · rename_i bad
    exact ⟨_,before.trans (check.guard_bad lo hi h eq bad),cmp_rel h,mem⟩

/-- The guest ST executes no command-port test, even for word 9999. -/
theorem Block.st (code : Block bs ip (ops ip (.basic (.st a b))))
    (lo : 2560 ≤ ip) (hi : ip < 6400000) (rel : Rel w initial s x) (ha : a ≤ 26) (hb : b ≤ 26) :
    if s.regs a < guestWords then
      Reaches bs w initial ip x (ip+40) (Isa.execB (.st a b) s) 6
    else Reject bs w initial ip x s 7 := by
  change Block bs ip (.loadA (bankDisp a) :: .loadD (bankDisp b) ::
    (guardOps ip ++ [.storeAt, .jmp8 14])) at code
  obtain ⟨u,reads,h,eq,v,mem⟩ := code.pair rel ha hb
  have check := code.tail.tail
  split
  · rename_i ok
    obtain ⟨tested,tail⟩ := check.guard_ok h eq ok
    have hw := cmp_rel h
    have mov := w.stored (.ram ok) u.cmp.mem (u.cmp.reg .rdx).toNat
    have atIndex := hw.index eq ok
    rw [← atIndex] at mov
    refine ⟨_,((reads.trans tested).trans (tail.one (tick_storeAt mov))).trans
      (tail.tail.skip (by decide) _ _),?_⟩
    rw [atIndex]
    have post := hw.store ok (u.cmp.reg .rdx)
    change (u.cmp.reg .rdx).toNat = _ at v
    rw [v] at post ⊢
    exact post
  · rename_i bad
    exact ⟨_,reads.trans (check.guard_bad lo hi h eq bad),cmp_rel h,mem⟩

/-- Exit is observed *at* SYSCALL, not after an assumed OS action. -/
def Exit125 (bs : Bytes) (x : State) : Prop :=
  fetch bs 0x177 = some .syscall ∧ x.reg .rax = 60 ∧ x.reg .rdi = 125

theorem exit125 {bundle} (file : LinuxSeed.decode bs = some bundle) (e : Env) (x : State) :
    ∃ y, Steps bs e 0x16d x 0x177 y 2 ∧ Exit125 bs y ∧ y.mem = x.mem ∧
      ∀ r, r ≠ .rax → r ≠ .rdi → y.reg r = x.reg r := by
  have code := exit_block file
  refine ⟨(x.set .rdi 125).set .rax 60, .step code.head rfl (.step code.tail.head rfl .refl),
    ⟨code.tail.tail.head,rfl,rfl⟩, rfl, ?_⟩
  intro r a d
  simp [State.set, a, d]

/-- RET reads the actual eight bytes at RSP. The saved address is a caller
input, not obtained by inspecting the result of running the module. -/
theorem Block.ret (code : Block bs ip [.ret]) (h : Entry w x) :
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

end FormLang.Stage2.LinuxExec
