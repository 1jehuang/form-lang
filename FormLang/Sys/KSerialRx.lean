import FormLang.Sys.KSerial

/-! Exclusive initialized COM1, DLAB clear. Replay masked LSR samples in
positive descending slots and RBR at zero. Never retry a line error (LSR
reads can clear it). Only status 1 authorizes use of register 20. -/
namespace FormLang.Sys.KSerialRx
open Isa X86PortMmio

def rx : Sys Unit := do
  let status ← var 0
  let one ← imm 1
  let left := arg 1
  whileNz left do
    let sample ← load left
    ifZero sample (setSub left left one) do
      let bad ← sub sample one
      ifZero bad (do
        let _ ← load status
        setImm status 1) (setImm status 2)
      setImm left 0

inductive Result where
  | timeout
  | lineError
  | byte (value : Nat)
  deriving DecidableEq, Repr

abbrev IOPlan := X86PortMmio.Prog Result

/-- Ignore THRE and TEMT. OE, PE, FE, BI and FIFO error override DR. -/
def poll : Nat → IOPlan
  | 0 => .ret .timeout
  | n+1 => .rd .port (base+5) .b8 fun v =>
    if v &&& 0x9f = 0 then poll n
    else if v &&& 0x9f = 1 then .rd .port base .b8 fun b => .ret (.byte b)
    else .ret .lineError

private def result (s : MSt) : Result :=
  if s.regs 16 = 0 then .timeout else if s.regs 16 = 1 then .byte (s.regs 20) else .lineError

-- Invalid port width admits no Run, even for an adversarial device.
private def trap : IOPlan := .rd .port base .b64 fun _ => .ret .timeout

/-- Execute the compiled ISA with volatile semantics at just the two loads. -/
def drive : Nat → Int → MSt → IOPlan
  | 0, _, _ => trap
  | f+1, pc, s =>
    match fetch (compile (gen rx)) pc with
    | none => if pc = (compile (gen rx)).length then .ret (result s) else trap
    | some (.basic (.ld 18 1)) => .rd .port (base+5) .b8 fun v =>
        drive f (pc+1) {s with regs := upd s.regs 18 (v &&& 0x9f)}
    | some (.basic (.ld 20 16)) => .rd .port base .b8 fun b =>
        drive f (pc+1) {s with regs := upd s.regs 20 b}
    | some i => let p := stepI i pc s; drive f p.1 p.2.1

private def sample (s : MSt) (v : Nat) : MSt :=
  {s with regs := upd s.regs 18 (v &&& 0x9f)}

private theorem headStep (f : Nat) (s : MSt) : drive (f+1) 2 s =
    drive f (if s.regs 1 = 0 then 15 else 3) s := rfl
private theorem readStep (f : Nat) (s : MSt) : drive (f+1) 3 s =
    .rd .port (base+5) .b8 (fun v => drive f 4 (sample s v)) := rfl
private theorem testStep (f : Nat) (s : MSt) : drive (f+1) 4 s =
    drive f (if s.regs 18 = 0 then 13 else 5) s := rfl
private theorem busyStep (f : Nat) (s : MSt) : drive (f+2) 13 s =
    drive f 2 (execB (.sub 1 1 17) s) := rfl
private theorem checkStep (f : Nat) (s : MSt) : drive (f+2) 5 s =
    drive f (if s.regs 18 - s.regs 17 = 0 then 9 else 7) (execB (.sub 19 18 17) s) := rfl
private theorem jumpStep (f : Nat) (s : MSt) : drive (f+2) 12 s = drive f 2 s := rfl
private theorem haltStep (f : Nat) (s : MSt) : drive (f+1) 15 s = .ret (result s) := rfl
private theorem finish (f : Nat) (s : MSt) : drive (f+7) 11 s =
    .ret (result (execB (.li 1 0) s)) := by
  change drive (f+6) 12 (execB (.li 1 0) s) = _
  rw [jumpStep,headStep,ite_eq_left (show (execB (.li 1 0) s).regs 1 = 0 from rfl),haltStep]
private theorem badStep (f : Nat) (s : MSt) : drive (f+9) 7 s = .ret .lineError := by
  have h : drive (f+9) 7 s = drive (f+7) 11 (execB (.li 16 2) s) := rfl
  rw [h]
  rw [finish]; rfl
private theorem goodStep (f : Nat) (s : MSt) : drive (f+9) 9 s =
    .rd .port base .b8 (fun b => .ret (.byte b)) := by
  have h : drive (f+9) 9 s = X86PortMmio.Prog.rd .port base .b8 (fun b => drive (f+7) 11
    (execB (.li 16 1) {s with regs := upd s.regs 20 b})) := rfl
  rw [h]
  simp only [finish]; rfl

private theorem loopPorts (n f : Nat) (s : MSt) (b : s.regs 1 = n)
    (z : s.regs 16 = 0) (o : s.regs 17 = 1) (fuel : 5*n+14 ≤ f) :
    drive f 2 s = poll n := by
  obtain ⟨g,hg⟩ : ∃ g, f = g+14 := ⟨f-14, by omega⟩
  subst f
  induction n generalizing s g with
  | zero =>
    rw [headStep,b,ite_eq_left rfl]
    rw [haltStep]
    simp [result,z,poll]
  | succ n ih =>
    rw [headStep,ite_eq_right (show s.regs 1 ≠ 0 by omega),readStep,poll]
    apply congrArg (X86PortMmio.Prog.rd .port (base+5) .b8)
    funext v
    rw [testStep,show (sample s v).regs 18 = v &&& 0x9f from rfl]
    split
    · rw [busyStep]
      obtain ⟨k,rfl⟩ : ∃ k, g = k+5 := ⟨g-5,by omega⟩
      exact ih (execB (.sub 1 1 17) (sample s v)) (by simp [execB,sample,upd,b,o]) z o k (by omega)
    · rw [checkStep,show (sample s v).regs 18 = v &&& 0x9f from rfl,
        show (sample s v).regs 17 = 1 from o]
      split
      · rw [goodStep,ite_eq_left (by omega)]
      · rw [badStep,ite_eq_right (by omega)]

theorem ports (s : MSt) : drive (5*s.regs 1+16) 0 s = poll (s.regs 1) := by
  have init (f : Nat) : drive (f+2) 0 s = drive f 2 (execB (.li 17 1) (execB (.li 16 0) s)) := rfl
  rw [init]
  exact loopPorts _ _ _ rfl rfl rfl (Nat.le_refl _)

namespace Target
open Backend.X64

-- R8 status, RCX one, RSI remaining, RAX sample then difference then data.
-- IN AL,DX; AND EAX,159 or MOVZX EAX,AL (never retain stale high bits).
def blockBytes (rel : Int) : Instr → Except String (List UInt8)
  | .basic (.ld 18 1) => do return (← enc 0 (.movI 2 (base+5))) ++ [0xec,0x25,0x9f,0,0,0]
  | .basic (.ld 20 16) => do return (← enc 0 (.movI 2 base)) ++ [0xec,0x0f,0xb6,0xc0]
  | .basic (.sub 19 18 17) => enc 0 (.subR 0 1)
  | .bz 19 d => KSerial.Target.blockBytes rel (.bz 18 d)
  | .basic (.li 16 2) => enc 0 (.movI 8 2)
  | i => KSerial.Target.blockBytes rel i

def image : Except String (List UInt8) := do
  let code := compile (gen rx)
  let sizes ← code.mapM fun i => List.length <$> blockBytes 0 i
  let pos := fun k => ((sizes.take k).sum : Int)
  let parts ← code.zipIdx.mapM fun (i,k) => do
    let d := match i with | .bz _ d | .jmp d => d | _ => 1
    let dest := (k : Int) + d
    if dest < 0 || dest > code.length then throw "invalid target"
    let bs ← blockBytes (pos dest.toNat - pos (k+1)) i
    if bs.length != sizes[k]! then throw "unstable block size"
    return bs
  let exit ← enc 0 .ret
  return parts.flatten ++ exit

inductive Decoded where
  | cpu (i : XInstr)
  | input
  | mask
  | extendByte

def walk : Nat → Nat → List Nat → Option (List (Nat × Decoded))
  | _, _, [] => some []
  | 0, _, _ => none
  | f+1, pc, bs => do
    let (ins,len) ← match bs with
      | 0xec :: _ => some (Decoded.input,1)
      | 0x25 :: 0x9f :: 0 :: 0 :: 0 :: _ => some (.mask,5)
      | 0x0f :: 0xb6 :: 0xc0 :: _ => some (.extendByte,3)
      | _ => (dec bs).map fun (i,n) => (.cpu i,n)
    return (pc,ins) :: (← walk f (pc+len) (bs.drop len))

theorem decoded : ∃ bs, image = .ok bs ∧ bs.length = 114 ∧
    walk 24 0 (bs.map UInt8.toNat) = some [
    (0,.cpu (.zero 8)), (3,.cpu (.movI 1 1)), (13,.cpu (.test 6)), (16,.cpu (.jz 91)),
    (22,.cpu (.movI 2 (base+5))), (32,.input), (33,.mask), (38,.cpu (.test 0)),
    (41,.cpu (.jz 58)), (47,.cpu (.subR 0 1)), (50,.cpu (.test 0)), (53,.cpu (.jz 15)),
    (59,.cpu (.movI 8 2)), (69,.cpu (.jmp 24)), (74,.cpu (.movI 2 base)),
    (84,.input), (85,.extendByte), (88,.cpu (.movI 8 1)), (98,.cpu (.zero 6)),
    (100,.cpu (.jmp 3)), (105,.cpu (.subR 6 1)), (108,.cpu (.jmp (-100))),
    (113,.cpu .ret)] := ⟨_,rfl,rfl,rfl⟩
end Target

/-- Pure replay, with one slot per remaining poll and no value sentinel. -/
def scan (m : Nat → Nat) : Nat → Result
  | 0 => .timeout
  | n+1 => if m (n+1) = 0 then scan m n else if m (n+1) = 1 then .byte (m 0) else .lineError

def Post (s t : MSt) (k : Cost Res) : Prop :=
  t.mem = s.mem ∧ k.get .store = 0 ∧ k.get .load ≤ s.regs 1 + 1 ∧ t.regs 1 = 0 ∧
  match scan s.mem (s.regs 1) with
  | .timeout => t.regs 16 = 0 ∧ k.get .load = s.regs 1
  | .lineError => t.regs 16 = 2 ∧ k.get .load ≤ s.regs 1
  | .byte b => t.regs 16 = 1 ∧ t.regs 20 = b

private def loop : Stmt := .whilenz 1 (.seq (.basic (.ld 18 1))
  (.ifz 18 (.basic (.sub 1 1 17)) (.seq (.seq (.basic (.sub 19 18 17))
    (.ifz 19 (.seq (.basic (.ld 20 16)) (.basic (.li 16 1))) (.basic (.li 16 2))))
    (.basic (.li 1 0)))))

private theorem simulate (n : Nat) (s : MSt) (b : s.regs 1 = n) (z : s.regs 16 = 0)
    (o : s.regs 17 = 1) : ∃ t k, Eval loop s t k ∧ Post s t k := by
  induction n generalizing s with
  | zero => exact ⟨_,_,.w_z b,by simp [Post,b,scan,z,brC,mk]⟩
  | succ n ih =>
    have nz : s.regs 1 ≠ 0 := by omega
    by_cases h : s.mem (n+1) = 0
    · let next := execB (.sub 1 1 17) (execB (.ld 18 1) s)
      have bn : next.regs 1 = n := by simp [next,execB,upd,b,o]
      obtain ⟨t,k,ev,p⟩ := ih next bn z o
      refine ⟨_,_,.w_nz nz (.seq .basic (.ifz_z ?_ .basic)) ev,?_⟩
      · simp [execB,upd,b,h]
      · simp only [Post,bn,show next.mem = s.mem from rfl] at p
        simp [Post,b,scan,h,brC,bcost,mk]
        cases hs : scan s.mem n <;> simp [hs] at p ⊢ <;> simp only [p.1, true_and] <;> omega
    · by_cases d : s.mem (n+1) = 1
      · refine ⟨_,_,.w_nz nz (.seq .basic (.ifz_nz ?_ (.seq (.seq .basic
          (.ifz_z ?_ (.seq .basic .basic))) .basic))) (.w_z rfl),?_⟩ <;>
          simp [Post,execB,upd,b,o,z,scan,d,brC,bcost,mk]
      · refine ⟨_,_,.w_nz nz (.seq .basic (.ifz_nz ?_ (.seq (.seq .basic
          (.ifz_nz ?_ .basic)) .basic))) (.w_z rfl),?_⟩ <;>
          simp [Post,execB,upd,b,o,scan,h,d,brC,bcost,mk] <;> omega

/-- Ordinary Sys and ISA replay agree, including costs and memory preservation. -/
theorem checked (s : MSt) : ∃ t k, Eval (gen rx) s t k ∧
    Steps (compile (gen rx)) 0 s (compile (gen rx)).length t k ∧ Post s t k := by
  let init := execB (.li 17 1) (execB (.li 16 0) s)
  obtain ⟨t,k,ev,p⟩ := simulate (s.regs 1) init rfl rfl rfl
  have e : Eval (gen rx) s t _ := Eval.seq (.seq .basic .basic) ev
  refine ⟨_,_,e,sys_correct rx e,?_⟩
  simpa [Post,bcost,mk] using (show Post s t k from p)

/-- For arbitrary devices, even ones with side effects on every read. -/
theorem bounded {S : Type} {D : DeviceSpec S} {u u' : S} {tr r} (s : MSt)
    (h : Run D u (drive (5*s.regs 1+16) 0 s) tr r u') :
    tr.length ≤ s.regs 1 + 1 ∧ (∀ b, r = .byte b → b < 256) := by
  rw [ports] at h
  generalize s.regs 1 = n at *
  induction n generalizing u tr r with
  | zero => cases h; simp
  | succ n ih =>
    cases h with
    | rd _ _ rest =>
      dsimp only at rest
      split at rest
      · obtain ⟨len,fit⟩ := ih rest
        exact ⟨Nat.succ_le_succ len,fit⟩
      · split at rest
        · cases rest with
          | rd _ read done =>
            cases done
            have fit := D.read_fits _ _ _ _ _ _ read
            simp
            exact fit
        · cases rest; simp
end FormLang.Sys.KSerialRx
