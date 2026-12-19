import FormLang.Machine.Proc

/-! Instruction selection, distinct from decoding and from source evaluation.
This code is used to recognize acceptable bytes, not to execute them. -/
namespace FormLang.Machine.Proc

def disp (i : Nat) : Word := -(8 * UInt64.ofNat (i+1))

def operand (r : Reg) : Val → Ins
  | .slot i => .get r (disp i)
  | .lit v => .mov r v

def save (i : Nat) : List Reg → List Ins
  | [] => []
  | r::rs => .put r (disp i) :: save (i+1) rs

def prepare : List Reg → List Val → List Ins
  | r::rs, v::vs => operand r v :: prepare rs vs
  | _, _ => []

def Op.code : Op → List Ins
  | .add => [.add] | .wrap => [.sub] | .sub => [.clearDX, .sub, .cmovB]
  | .mul => [.mul] | .div => [.clearDX, .div] | .rem => [.clearDX, .div, .fromDX]
  | .band => [.band] | .bor => [.bor] | .bxor => [.bxor]
  | .shl => [.shl] | .shr => [.shr]

def lower : Stmt → Block
  | .enter n k => ⟨[.pushBP, .movBP] ++
      (if frameSize k == 0 then [] else [.alloc (frameSize k)]) ++ save 0 (args.take n), none⟩
  | .assign i x => ⟨[operand .ax x, .put .ax (disp i)], none⟩
  | .binary i op x y => ⟨[operand .ax x, operand .cx y] ++ op.code ++ [.put .ax (disp i)], none⟩
  | .addr i a => ⟨[.lea a, .put .ax (disp i)], none⟩
  | .load i w x d => ⟨[operand .ax x, .load w d, .put .ax (disp i)], none⟩
  | .store w a v d => ⟨[operand .ax a, operand .cx v, .store w d], none⟩
  | .jump q => ⟨[], some (.jmp q)⟩
  | .branch c x y q => ⟨[operand .ax x, operand .cx y, .cmp], some (.jcc c q)⟩
  | .call q vs => ⟨prepare args vs, some (.call q)⟩
  | .capture i => ⟨[.put .ax (disp i)], none⟩
  | .leave x => ⟨[operand .ax x, .leave], some .ret⟩

theorem slot_eq (f : Frame) (i : Nat) : f.bp + disp i = f.slot i := by
  simp [Frame.slot, disp, UInt64.sub_eq_add_neg]

theorem operand_exec (r : Reg) (x : Val) (t : CPU) :
    (operand r x).exec t = some (t.set r (x.get t.f)) := by
  cases x <;> simp only [operand, Ins.exec, slot_eq, Val.get]

theorem put_exec (r : Reg) (i : Nat) (t : CPU) :
    (Ins.put r (disp i)).exec t = some {t with f := t.f.write i (t.r r)} := by
  simp only [Ins.exec, Frame.write, slot_eq]

end FormLang.Machine.Proc
