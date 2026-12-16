import FormLang.Stage2.SimdGuestPaths

/-! Slot 37 is host-ported. The first **24 bytes** of a store agree with
the ordinary store, including the relocated bounds check. The remaining
bytes do not: CMP EAX,9999 and JNE +9 skip the dispatch CALL and padding
precisely on the certified address range. We need no CALL or port oracle. -/
namespace FormLang.Stage2.SimdGuest.Host
open Artifact (Bytes)
open Hardware MemoryAccess LinuxSeed
open LinuxExec (State Op Block Steps tick ops bankDisp guardOps)

variable {bs : Bytes} {ip a b : Nat} {w : Window} {initial x : State} {s : Isa.MSt}

private def stem (ip a b : Nat) : List Op :=
  .loadA (bankDisp a) :: .loadD (bankDisp b) :: (guardOps ip ++ [.storeAt])

private def first (s : Slot) := (bytes [s.x,s.y,s.z]).map UInt8.toNat
private def last (s : Slot) := (bytes [s.u,s.v]).map UInt8.toNat

private theorem split (s : Slot) : (bytes s.words).map UInt8.toNat = first s ++ last s := by
  rw [first,last,←List.map_append,←bytes_append]; rfl

private theorem shared (lo : 2560 ≤ ip) (ok : supported (.basic (.st a b)) = true) :
    first (slot true ip (.basic (.st a b))) = (stem ip a b).flatMap Op.enc := by
  obtain ⟨pad,wire⟩ := LinuxExec.slot_bytes lo ok
  have ordinary : ops ip (.basic (.st a b)) = stem ip a b ++ [.jmp8 14] := rfl
  rw [split,ordinary,List.flatMap_append,List.append_assoc] at wire
  have len : (first (slot false ip (.basic (.st a b)))).length =
      ((stem ip a b).flatMap Op.enc).length := by
    rw [first,List.length_map,bytes_length]; rfl
  exact List.append_inj_left wire len

private def trailer : List Op := [.cmpEax 9999, .jne 9]

private theorem store_block (lo : 2560 ≤ ip) (ok : supported (.basic (.st a b)) = true)
    (wire : slice bs ip 40 = bytes (slot true ip (.basic (.st a b))).words) :
    Block bs ip (stem ip a b ++ trailer) := by
  let s := slot true ip (.basic (.st a b))
  apply Block.of_slice wire
  refine ⟨0xe8 :: (bytes [s.v]).map UInt8.toNat, ?_⟩
  have encoded : (bytes [s.u]).map UInt8.toNat = trailer.flatMap Op.enc ++ [0xe8] := by
    change (bytes [16720023734452686653]).map UInt8.toNat = _
    decide +kernel
  rw [split,shared lo ok,List.flatMap_append,List.append_assoc,last,
    show [s.u,s.v] = [s.u] ++ [s.v] by rfl,bytes_append,List.map_append,encoded,List.append_assoc]
  rfl

/-- The compare reads EAX, not the whole RAX. A lower bound alone would
not rule out high words congruent to 9999. The address bound is essential. -/
private theorem bypass (code : Block bs (ip+24) trailer) (rel : Rel w initial s x)
    (eq : (x.reg .rax).toNat = a) (high : 9999 < a) (low : a < guestWords) :
    Reaches bs w initial (ip+24) x (ip+40) s 2 := by
  have small : a < 2^32 := Nat.lt_trans low (by decide)
  have nz : (x.cmpEax 9999).zf = false := by
    simp only [State.cmpEax,State.setFlags,Nat.mod_eq_of_lt small,eq,beq_eq_false_iff_ne]
    exact Nat.ne_of_gt high
  refine ⟨x.cmpEax 9999,.step code.head rfl (code.tail.one ?_),
    rel.scratch rfl rfl (fun _ _ _ => rfl)⟩
  simp only [tick,IntegerControl.taken,nz,Bool.false_eq_true,ite_false]
  apply LinuxExec.jump_eq
  change ((ip+31 : Nat) : Int) + 9 = _
  omega

theorem storeWord (lo : 2560 ≤ ip) (ok : supported (.basic (.st a b)) = true)
    (wire : slice bs ip 40 = bytes (slot true ip (.basic (.st a b))).words)
    (rel : Rel w initial s x) (small : s.regs a < guestWords) (high : 9999 < s.regs a) :
    Reaches bs w initial ip x (ip+40) (Isa.execB (.st a b) s) 7 := by
  have code := store_block lo ok wire
  change Block bs ip (.loadA (bankDisp a) :: .loadD (bankDisp b) ::
    (guardOps ip ++ .storeAt :: trailer)) at code
  simp only [supported,decide_eq_true_eq] at ok
  obtain ⟨u,reads,h,eq,val⟩ := pair code rel ok.1 ok.2
  obtain ⟨tested,tail,hw⟩ := guard code.tail.tail h eq small
  let v := u.cmp.reg .rdx
  have mov : MemoryAccess.store w.env u.cmp.mem u.cmp.sib 8 v.toNat =
      .ok (w.put u.cmp.mem (lower (s.regs a)) v.toNat) := by
    rw [hw.index eq small,MemoryAccess.store,w.lowWrite _ small]; rfl
  have write := tail.one (LinuxExec.tick_storeAt mov)
  have post := bypass (ip := ip) tail.tail (hw.put small v) eq high small
  change v.toNat = _ at val
  have path := post.pre ((reads.trans tested).trans write)
  rw [val] at path
  exact path

end FormLang.Stage2.SimdGuest.Host
