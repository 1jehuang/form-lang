import FormLang.Stage2.HostPortCall

/-!
# Actual host-mode guards and memory instructions

Both halves are legal up to the exclusive host limit. That limit is small
enough to compare EAX to 9999 without introducing any false positives.
The store happens *before* this test, including on repeated commands.
-/
namespace FormLang.Stage2.HostPort
open Artifact (Bytes)
open Hardware MemoryAccess LinuxSeed
open LinuxExec (State Block Op tick ops bankDisp guardOps)
open SimdGuest.Host (lower)

variable {bs : Bytes} {w : Window} {ip a b : Nat} {initial x : State} {s : Isa.MSt}
  {rest : List Op}

def Reaches (bs : Bytes) (w : Window) (initial : State) (ip : Nat) (x : State)
    (j : Nat) (t : Isa.MSt) (n : Nat) :=
  ∃ y, LinuxExec.Steps bs w.env ip x j y n ∧ Rel w initial t y

private theorem guard (code : Block bs (ip+8) (guardOps ip ++ rest))
    (h : Rel w initial s x) (eq : (x.reg .rax).toNat = a) (ok : a < hostWords) :
    LinuxExec.Steps bs w.env (ip+8) x (ip+20) x.cmp 2 ∧ Block bs (ip+20) rest ∧
      Rel w initial s x.cmp := by
  have good : x.cmp.cf = true := by
    simp only [State.cmp, State.setFlags, decide_eq_true_eq, eq, h.limit, ok]
  change Block bs (ip+8) (.cmpALimit :: .jb 7 :: .nop :: .nop :: .jmp (LinuxExec.badDisp ip) :: rest) at code
  refine ⟨.step code.head rfl (code.tail.one ?_),code.tail.tail.tail.tail.tail,
    h.scratch rfl rfl (fun _ _ _ => rfl)⟩
  simp only [tick,IntegerControl.taken,good,ite_true]
  apply LinuxExec.jump_eq
  change ((ip+13 : Nat) : Int) + 7 = _
  omega

theorem loadWord (code : Block bs ip (ops ip (.basic (.ld a b))))
    (rel : Rel w initial s x) (ha : a ≤ 26) (hb : b ≤ 26) (ok : s.regs b < hostWords) :
    Reaches bs w initial ip x (ip+40) (Isa.execB (.ld a b) s) 10 := by
  change Block bs ip (.loadA (bankDisp b) :: (List.replicate 4 .nop ++
    (guardOps ip ++ [.loadAt, .saveA (bankDisp a), .jmp8 10]))) at code
  let u := x.set .rax (UInt64.ofNat (s.regs b))
  have first : LinuxExec.Steps bs w.env ip x (ip+4) u 1 :=
    code.one (LinuxExec.tick_loadA (rel.localRel.read hb))
  have eq : (u.reg .rax).toNat = s.regs b := Nat.mod_eq_of_lt (rel.localRel.word hb)
  have hu : Rel w initial s u := rel.follow (rel.localRel.setA _) rfl
  obtain ⟨nops,check⟩ := code.tail.nops w.env u
  obtain ⟨tested,tail,hw⟩ := guard check hu eq ok
  have read : MemoryAccess.load w.env u.cmp.mem u.cmp.sib 8 = .ok (s.mem (s.regs b)) := by
    rw [index hw.toEntry eq ok,MemoryAccess.load,fullRead w ok,← hw.ram _ ok]; rfl
  let v := UInt64.ofNat (s.mem (s.regs b))
  let y := u.cmp.set .rax v
  have mov : LinuxExec.Steps bs w.env (ip+20) u.cmp (ip+24) y 1 := tail.one (LinuxExec.tick_loadAt read)
  have hy : Rel w initial s y := hw.follow (hw.localRel.setA v) rfl
  have write := w.stored (.reg ha) y.mem (y.reg .rax).toNat
  rw [← hy.address ha] at write
  have save := (tail.tail.one (LinuxExec.tick_saveA write)).trans (tail.tail.tail.skip (by decide) _ _)
  rw [hy.address ha] at save
  have post := hy.follow (hy.localRel.save ha (y.reg .rax)) rfl
  have value : (y.reg .rax).toNat = s.mem (s.regs b) := Nat.mod_eq_of_lt (hy.ram.bounded _ ok)
  rw [value] at post save
  exact ⟨_,(((first.trans nops).trans tested).trans mov).trans save,post⟩

private theorem store_prefix (code : Block bs ip (stem ip a b ++ trailer))
    (rel : Rel w initial s x) (ha : a ≤ 26) (hb : b ≤ 26) (ok : s.regs a < hostWords) :
    ∃ y, LinuxExec.Steps bs w.env ip x (ip+24) y 5 ∧
      Rel w initial (Isa.execB (.st a b) s) y ∧ (y.reg .rax).toNat = s.regs a ∧
      (y.reg .rdx).toNat = s.regs b ∧ Block bs (ip+24) trailer := by
  change Block bs ip (.loadA (bankDisp a) :: .loadD (bankDisp b) ::
    (guardOps ip ++ .storeAt :: trailer)) at code
  obtain ⟨u,first,h,eq,val⟩ := SimdGuest.Host.pair code rel.localRel ha hb
  obtain ⟨tested,tail,hw⟩ := guard code.tail.tail (rel.follow h rfl) eq ok
  let v := u.cmp.reg .rdx
  have mov : MemoryAccess.store w.env u.cmp.mem u.cmp.sib 8 v.toNat =
      .ok (w.put u.cmp.mem (lower (s.regs a)) v.toNat) := by
    rw [index hw.toEntry eq ok,MemoryAccess.store,fullWrite w ok]; rfl
  have write := tail.one (LinuxExec.tick_storeAt mov)
  have post := hw.put ok v
  change v.toNat = _ at val
  rw [val] at post write
  exact ⟨_,(first.trans tested).trans write,post,eq,val,tail.tail⟩

/-- All ordinary store addresses, on either side of the port and in both
halves. A nonzero high dword cannot impersonate the command index. -/
theorem storeWord (code : Block bs ip (stem ip a b ++ trailer))
    (rel : Rel w initial s x) (ha : a ≤ 26) (hb : b ≤ 26) (ok : s.regs a < hostWords)
    (off : s.regs a ≠ 9999) : Reaches bs w initial ip x (ip+40) (Isa.execB (.st a b) s) 7 := by
  obtain ⟨y,pre,h,eq,_,tail⟩ := store_prefix code rel ha hb ok
  have small : s.regs a < 2^32 := Nat.lt_trans ok (by decide)
  have nz : (y.cmpEax 9999).zf = false := by
    simp only [State.cmpEax,State.setFlags,eq,Nat.mod_eq_of_lt small,beq_eq_false_iff_ne]
    exact off
  refine ⟨y.cmpEax 9999,pre.trans (.step tail.head rfl (tail.tail.one ?_)),
    h.scratch rfl rfl (fun _ _ _ => rfl)⟩
  simp only [tick,IntegerControl.taken,nz,Bool.false_eq_true,ite_false]
  apply LinuxExec.jump_eq
  change ((ip+31 : Nat) : Int) + 9 = _
  omega

/-- Actual dispatch operands and flags. The reply is not consulted at any
point in the caller up to the first byte of E8. -/
theorem send (code : Block bs ip (stem ip a b ++ trailer))
    (rel : Rel w initial s x) (ha : a ≤ 26) (hb : b ≤ 26) (hit : s.regs a = 9999)
    (after : Nat → Nat) :
    ∃ y, LinuxExec.Steps bs w.env ip x (ip+31) y 7 ∧
      Sent w initial s ⟨s.regs b,Isa.upd s.mem 9999 (s.regs b),after⟩ y := by
  obtain ⟨y,pre,h,eq,val,tail⟩ := store_prefix code rel ha hb (by rw [hit]; decide)
  have addr := eq.trans hit
  have flags : (y.cmpEax 9999).cf = false ∧ (y.cmpEax 9999).zf = true := by
    simp only [State.cmpEax,State.setFlags,addr]; decide
  have updated := h.scratch (y := y.cmpEax 9999) rfl rfl (fun _ _ _ => rfl)
  rw [Isa.execB,hit] at updated
  refine ⟨_,pre.trans (.step tail.head rfl (tail.tail.one ?_)),
    updated,by simp [Isa.upd],addr,val,flags.1,flags.2⟩
  simp only [tick,IntegerControl.taken,flags.2,ite_true]
  rfl

end FormLang.Stage2.HostPort
