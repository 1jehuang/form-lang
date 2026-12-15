import FormLang.Architecture.BootRestore

namespace FormLang.Architecture.ServicePlatformSwitchPops
open Sys.X86Trap (St)
open Backend.X64Trap

/-- After the segment prefix, ADD skips two slots. Its arithmetic flags
are dead because the following IRETQ replaces them from the frame. -/
def step (bs : List UInt8) (s : St) : Option (List UInt8 × St) :=
  match decode bs with
  | some (.pop r, tail) => (eval (.pop r) s).map (tail, ·)
  | some (.iretq, tail) => (eval .iretq s).map (tail, ·)
  | _ => match bs with
    | 0x48 :: 0x83 :: 0xc4 :: 0x10 :: tail => some (tail, {s with rsp := s.rsp + 2})
    | _ => none

def run : Nat → List UInt8 → St → Option (List UInt8 × St)
  | 0, bs, s => some (bs,s)
  | n+1, bs, s => do
    let (tail,t) ← step bs s
    run n tail t

private def finish : List UInt8 := [0x48,0x83,0xc4,0x10] ++ encode .iretq

private theorem suffix (rs : List Reg) (s : St) (tail : List UInt8) :
    run (rs.length + 2) (bytes (rs.map Op.pop) ++ (finish ++ tail)) s =
      ((runOps (rs.map Op.pop) s).bind fun t => eval .iretq {t with rsp := t.rsp + 2}).map
        (fun t => (tail,t)) := by
  induction rs generalizing s with
  | nil =>
    change run 1 (encode .iretq ++ tail) {s with rsp := s.rsp + 2} = _
    rw [run]
    unfold step
    rw [decode_encode]
    cases h : eval .iretq {s with rsp := s.rsp + 2} <;> simp [runOps, h, run]
  | cons r rs ih =>
    simp only [List.length_cons, List.map_cons, bytes, List.flatMap_cons, List.append_assoc,
      runOps]
    rw [run]
    unfold step
    rw [decode_encode]
    exact ih {s with gpr := Sys.X86Trap.upd s.gpr r.num (s.mem s.rsp), rsp := s.rsp + 1}

private theorem layout : PairedImage.restoreBytes.data.toList.drop 10 =
    bytes (restore bootRegs) ++ finish := by decide +kernel

theorem pinned (s : St) (tail : List UInt8) :
    run 17 (PairedImage.restoreBytes.data.toList.drop 10 ++ tail) s =
      (BootRestore.executeCode PairedImage.restoreBytes s).map (fun t => (tail,t)) := by
  have pops : runBytes 15 (PairedImage.restoreBytes.extract 10 33).data.toList s =
      runOps (restore bootRegs) s := bytes_execute (restore bootRegs) s
  have ret (t : St) : runBytes 1 (PairedImage.restoreBytes.extract 37 39).data.toList t =
      eval .iretq t := by
        change runBytes 1 (bytes [.iretq]) t = _
        simpa [runOps] using bytes_execute [.iretq] t
  rw [layout, List.append_assoc, BootRestore.executeCode]
  simp only [pops, ret]
  exact suffix bootRegs.reverse s tail

private theorem depleted (rs : List Reg) (s t : St) (j : Nat)
    (h : run j (bytes (rs.map Op.pop) ++ finish) s = some ([], t)) :
    j = rs.length + 2 := by
  induction rs generalizing s j with
  | nil =>
    cases j with
    | zero => simp [run, bytes, finish] at h
    | succ j =>
      change run j (encode .iretq) {s with rsp := s.rsp + 2} = _ at h
      cases j with
      | zero => simp [run, encode] at h
      | succ j =>
        rw [run] at h
        change ((eval .iretq {s with rsp := s.rsp + 2}).map ([], ·) >>= fun p =>
          run j p.1 p.2) = _ at h
        cases j with
        | zero => rfl
        | succ j => cases he : eval .iretq {s with rsp := s.rsp + 2} <;> rw [he] at h <;> cases h
  | cons r rs ih =>
    cases j with
    | zero => simp [run, finish] at h
    | succ j =>
      simp only [List.map_cons, bytes, List.flatMap_cons, List.append_assoc] at h
      rw [run] at h
      unfold step at h
      rw [decode_encode] at h
      exact congrArg Nat.succ (ih {s with gpr := Sys.X86Trap.upd s.gpr r.num (s.mem s.rsp), rsp := s.rsp + 1} j h)

theorem exact {s t : Sys.X86Trap.St} (j : Nat) :
    run j (PairedImage.restoreBytes.data.toList.drop 10) s = some ([], t) ↔
      j = 17 ∧ BootRestore.executeCode PairedImage.restoreBytes s = some t := by
  have eq := pinned s []
  rw [List.append_nil] at eq
  constructor
  · intro h
    have hj : j = 17 := depleted bootRegs.reverse s t j (layout ▸ h)
    refine ⟨hj, ?_⟩
    rw [hj, eq] at h
    simpa using h
  · rintro ⟨rfl, ht⟩
    rw [eq, ht]
    rfl

end FormLang.Architecture.ServicePlatformSwitchPops
