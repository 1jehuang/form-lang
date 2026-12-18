import FormLang.Sys.Exec
import FormLang.Sys.X86PortMmio
import FormLang.Backend.X64Enc

/-! COM1 TX reference for `scripts/kserial/tx.form`.
Stmt memory is pure, not volatile. Model successive inputs by
fresh slots indexed by remaining budget, and reserve slot zero for THR.
The target substitutes IN+mask and OUT for these accesses, not RAM at the
port numbers. Assume exclusive, initialized 16550 with DLAB clear, port
permission and uart16550 behaviour. Success means queued, not drained. -/
namespace FormLang.Sys.KSerial
open Isa X86PortMmio

def loop : Stmt := .whilenz 1 (.seq (.basic (.ld 18 1))
  (.ifz 18 (.basic (.sub 1 1 17)) (.seq (.seq (.basic (.st 16 0))
    (.basic (.li 16 1))) (.basic (.li 1 0)))))

/-- Replay witness: byte r0, budget r1, sent r16, one r17, THRE r18. -/
def tx : Stmt := .seq (.seq (.basic (.li 16 0)) (.basic (.li 17 1))) loop

/-- The instruction stream interpreted by `drive` and lowered by `Target.image`. -/
theorem generated : compile tx = [
    .basic (.li 16 0), .basic (.li 17 1), .bz 1 9, .basic (.ld 18 1), .bz 18 5,
    .basic (.st 16 0), .basic (.li 16 1), .basic (.li 1 0), .jmp 2,
    .basic (.sub 1 1 17), .jmp (-8)] := rfl

/-- Input slots beyond the actual read prefix are irrelevant. -/
def replay (m : Nat → Nat) : Nat → List Event → Prop
  | n+1, .rd _ _ _ v :: es => m (n+1) = (if v.testBit 5 then 32 else 0) ∧ replay m n es
  | _, _ => True

def Post (s t : MSt) (ok : Bool) (tr : List Event) (k : Cost Res) : Prop :=
  t.regs 16 = ok.toNat ∧ t.regs 1 = 0 ∧
  t.mem = (if ok then upd s.mem 0 (s.regs 0) else s.mem) ∧
  k.get .store = ok.toNat ∧ k.get .load + ok.toNat = tr.length ∧ k.get .load ≤ s.regs 1

private theorem simulate {n c : Nat} {u u' : Uart} {tr ok} (h : Run uart16550 u (putc c n) tr ok u')
    (s : MSt) (a : s.regs 0 = c) (b : s.regs 1 = n) (z : s.regs 16 = 0)
    (o : s.regs 17 = 1) (r : replay s.mem n tr) :
    ∃ t k, Eval loop s t k ∧ Post s t ok tr k := by
  induction n generalizing s tr ok u with
  | zero =>
    cases h
    exact ⟨_, _, .w_z b, z, b, rfl, rfl, rfl, Nat.zero_le _⟩
  | succ n ih =>
    cases h with
    | @rd _ _ _ _ _ _ v _ es _ _ _ rest =>
      rw [replay] at r
      have nz : s.regs 1 ≠ 0 := by omega
      by_cases hv : v.testBit 5 = true
      · simp only [hv, ite_true] at rest
        cases rest with
        | wr _ _ _ done =>
          cases done
          refine ⟨_, _, .w_nz nz (.seq .basic (.ifz_nz ?_ (.seq (.seq .basic .basic) .basic)))
            (.w_z rfl), ?_⟩
          · simp [execB, upd, b, r.1, hv]
          · simp [Post, execB, upd, z, b, brC, bcost, mk]
      · simp only [hv] at rest
        let next := execB (.sub 1 1 17) (execB (.ld 18 1) s)
        have bn : next.regs 1 = n := by simp [next, execB, upd, b, o]
        obtain ⟨t, k, ev, post⟩ := ih rest next a bn z o r.2
        refine ⟨_, _, .w_nz nz (.seq .basic (.ifz_z ?_ .basic)) ev, ?_⟩
        · simp [execB, upd, b, r.1, hv]
        · obtain ⟨p,q,d,e,f,g⟩ := post
          refine ⟨p,q,d,?_,?_,?_⟩ <;> simp [brC, bcost, mk, e, b] <;> omega

/-- Every permitted device run replays on the Stmt witness and the Form ISA,
including timeout. No fairness or readiness assumption. -/
theorem checked {u u' : Uart} {tr ok} (s : MSt)
    (h : Run uart16550 u (putc (s.regs 0) (s.regs 1)) tr ok u')
    (r : replay s.mem (s.regs 1) tr) :
    u'.sent = (if ok then u.sent ++ [s.regs 0] else u.sent) ∧
    ∃ t k, Eval tx s t k ∧ Steps (compile tx) 0 s (compile tx).length t k ∧
      Post s t ok tr k := by
  let init := execB (.li 17 1) (execB (.li 16 0) s)
  obtain ⟨t,k,ev,p⟩ := simulate h init rfl rfl rfl rfl r
  have runTx : Eval tx s t _ := Eval.seq (.seq .basic .basic) ev
  refine ⟨putc_spec _ _ h, _, _, runTx, compile_run runTx, ?_⟩
  simpa [Post, bcost, mk] using (show Post s t ok tr k from p)

/-- Every trace has such a memory, independently of the initial output cell. -/
theorem replay_exists (n : Nat) (tr : List Event) (old : Nat) :
    ∃ m, m 0 = old ∧ replay m n tr := by
  suffices ∀ f : Nat → Nat, ∃ m, (∀ i, n < i ∨ i = 0 → m i = f i) ∧ replay m n tr by
    obtain ⟨m,h,r⟩ := this (fun _ => old)
    exact ⟨m,h 0 (.inr rfl),r⟩
  induction n generalizing tr with
  | zero => intro f; exact ⟨f,fun _ _ => rfl,by simp [replay]⟩
  | succ n ih =>
    intro f
    match tr with
    | [] | .wr .. :: _ => exact ⟨f,fun _ _ => rfl,by simp [replay]⟩
    | .rd _ _ _ v :: es =>
      obtain ⟨m,h,r⟩ := ih es (upd f (n+1) (if v.testBit 5 then 32 else 0))
      refine ⟨m,fun i hi => ?_,by rw [replay]; exact ⟨by simpa [upd] using h (n+1) (.inl (by omega)), r⟩⟩
      rw [h i (by omega), upd, ite_eq_right (by omega)]

/-- Interactive interpretation of the compiled Form ISA. Only the two
selected access sites change semantics. A bad PC or exhausted fuel traps
(non-admitted access), distinct from returning false. -/
def trap : X86PortMmio.Prog Bool := .rd .port base .b64 fun _ => .ret false

def drive : Nat → Int → MSt → X86PortMmio.Prog Bool
  | 0, _, _ => trap
  | fuel+1, pc, s =>
    match fetch (compile tx) pc with
    | none => if pc = (compile tx).length then .ret (s.regs 16 != 0) else trap
    | some (.basic (.ld 18 1)) => .rd .port (base+5) .b8 fun v =>
        drive fuel (pc+1) {s with regs := upd s.regs 18 (if v.testBit 5 then 32 else 0)}
    | some (.basic (.st 16 0)) => .wr .port base .b8 (s.regs 0) (drive fuel (pc+1) s)
    | some i => let p := stepI i pc s; drive fuel p.1 p.2.1

private def sampled (s : MSt) (v : Nat) : MSt :=
  {s with regs := upd s.regs 18 (if v.testBit 5 then 32 else 0)}

private theorem head_step (f : Nat) (s : MSt) : drive (f+1) 2 s =
    drive f (if s.regs 1 = 0 then 11 else 3) s := rfl
private theorem halt_step (f : Nat) (s : MSt) : drive (f+1) 11 s =
    .ret (s.regs 16 != 0) := rfl
private theorem read_step (f : Nat) (s : MSt) : drive (f+1) 3 s =
    .rd .port (base+5) .b8 (fun v => drive f 4 (sampled s v)) := rfl
private theorem test_step (f : Nat) (s : MSt) : drive (f+1) 4 s =
    drive f (if s.regs 18 = 0 then 9 else 5) s := rfl
private theorem busy_step (f : Nat) (s : MSt) : drive (f+2) 9 s =
    drive f 2 (execB (.sub 1 1 17) s) := rfl
private theorem send_step (f : Nat) (s : MSt) : drive (f+1) 5 s =
    .wr .port base .b8 (s.regs 0) (drive f 6 s) := rfl
private theorem exit_step (f : Nat) (s : MSt) : drive (f+5) 6 s =
    drive f 11 (execB (.li 1 0) (execB (.li 16 1) s)) := by
  change drive (f+3) 8 (execB (.li 1 0) (execB (.li 16 1) s)) = _
  rfl

private theorem loop_ports (n f : Nat) (s : MSt) (b : s.regs 1 = n)
    (z : s.regs 16 = 0) (o : s.regs 17 = 1) (enough : 5*n+10 ≤ f) :
    drive f 2 s = putc (s.regs 0) n := by
  induction n generalizing s f with
  | zero =>
    obtain ⟨f,rfl⟩ := Nat.exists_eq_add_of_le' enough
    rw [head_step,b,ite_eq_left (rfl : (0:Nat) = 0),halt_step,z]; rfl
  | succ n ih =>
    obtain ⟨g,hg⟩ : ∃ g, f = g+10 := ⟨f-10, by omega⟩
    subst f
    rw [head_step, ite_eq_right (show s.regs 1 ≠ 0 by omega), read_step, putc]
    apply congrArg (X86PortMmio.Prog.rd .port (base+5) .b8)
    funext v
    rw [test_step]
    by_cases hv : v.testBit 5 = true
    · have h : (sampled s v).regs 18 ≠ 0 := by simp [sampled,upd,hv]
      rw [ite_eq_right h, send_step, exit_step, halt_step, ite_eq_left hv]; rfl
    · have h : (sampled s v).regs 18 = 0 := by simp [sampled,upd,hv]
      rw [ite_eq_left h, busy_step, ite_eq_right hv]
      exact ih (g+5) (execB (.sub 1 1 17) (sampled s v))
        (by simp [sampled,execB,upd,b,o]) z o (by omega)

/-- Equality of interaction trees, not just the final output. In particular
no speculative read at budget zero, no extra polling after first THRE. -/
theorem ports (s : MSt) : drive (5*s.regs 1+12) 0 s = putc (s.regs 0) (s.regs 1) := by
  have init (f : Nat) : drive (f+2) 0 s = drive f 2 (execB (.li 17 1) (execB (.li 16 0) s)) := rfl
  rw [init]
  exact loop_ports _ _ _ rfl rfl rfl (Nat.le_refl _)

/-- Word-sized ABI with a byte-valued argument. -/
def invoke (c : UInt8) (budget : UInt64) : X86PortMmio.Prog Bool :=
  drive (5*budget.toNat+12) 0
    ⟨fun i => if i = 0 then c.toNat else if i = 1 then budget.toNat else 0, fun _ => 0⟩

theorem transmit {u u' : Uart} {tr ok c budget}
    (h : Run uart16550 u (invoke c budget) tr ok u') :
    u'.sent = if ok then u.sent ++ [c.toNat] else u.sent := by
  let s : MSt := ⟨fun i => if i = 0 then c.toNat else if i = 1 then budget.toNat else 0,
    fun _ => 0⟩
  change Run uart16550 u (drive (5*s.regs 1+12) 0 s) tr ok u' at h
  rw [ports] at h
  exact putc_spec _ _ h

namespace Target
open Backend.X64

theorem mask (v : Nat) : v &&& 32 = (if v.testBit 5 then 32 else 0) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, show (32 : Nat) = 2^5 from rfl, Nat.testBit_two_pow]
  by_cases hi : 5 = i
  · subst i; cases h : v.testBit 5 <;> rfl
  · split <;> simp [hi]
    exact Nat.testBit_two_pow_of_ne hi

/-- Only these two extensions are outside X64.dec. IN AL,DX followed by
AND EAX,32 (zero extends into RAX), and OUT DX,AL. -/
inductive Op where
  | cpu (i : XInstr) (valid : XOk i)
  | sample
  | send

def bytes (rel : Int) : Op → Except String (List UInt8)
  | .cpu i _ => enc rel i
  | .sample => .ok [0xec, 0x83, 0xe0, 0x20]
  | .send => .ok [0xee]

theorem cpu_decodes {i : XInstr} {valid : XOk i} {rel : Int} {bs : List UInt8}
    (h : bytes rel (.cpu i valid) = .ok bs) (tail : List Nat) :
    dec (bs.map UInt8.toNat ++ tail) = some (withRel rel i, bs.length) :=
  enc_dec valid h tail

/-- Specialize only this register protocol: byte RDI, remaining RSI,
flag R8, one RCX, sample RAX, scratch RDX. Branches end their blocks. -/
def select : Instr → Except String (List Op)
  | .basic (.li 16 0) => .ok [.cpu (.zero 8) (by unfold XOk; decide)]
  | .basic (.li 17 1) => .ok [.cpu (.movI 1 1) (by constructor <;> decide)]
  | .bz 1 d => .ok [.cpu (.test 6) (by unfold XOk; decide), .cpu (.jz d) trivial]
  | .basic (.ld 18 1) => .ok [.cpu (.movI 2 (base+5)) (by constructor <;> decide), .sample]
  | .bz 18 d => .ok [.cpu (.test 0) (by unfold XOk; decide), .cpu (.jz d) trivial]
  | .basic (.st 16 0) => .ok [.cpu (.movI 2 base) (by constructor <;> decide),
      .cpu (.movR 0 7) (by constructor <;> decide), .send]
  | .basic (.li 16 1) => .ok [.cpu (.movI 8 1) (by constructor <;> decide)]
  | .basic (.li 1 0) => .ok [.cpu (.zero 6) (by unfold XOk; decide)]
  | .basic (.sub 1 1 17) => .ok [.cpu (.subR 6 1) (by constructor <;> decide)]
  | .jmp d => .ok [.cpu (.jmp d) trivial]
  | _ => .error "not a serial instruction"

def chunk (rel : Int) (ops : List Op) : Except String (List UInt8) := do
  return (← ops.mapM (bytes rel)).flatten

def blockBytes (rel : Int) (i : Instr) := select i >>= chunk rel

def image : Except String (List UInt8) := do
  let code := compile tx
  let sizes ← code.mapM fun i => List.length <$> blockBytes 0 i
  let pos := fun k => ((sizes.take k).sum : Int)
  let parts ← code.zipIdx.mapM fun (i,k) => do
    let d := match i with | .bz _ d | .jmp d => d | _ => 1
    let dest := (k : Int) + d
    if dest < 0 || dest > code.length then throw "invalid target"
    let bs ← blockBytes (pos dest.toNat - pos (k+1)) i
    if bs.length != sizes[k]! then throw "unstable block size"
    return bs
  let exit ← chunk 0 [.cpu (.movR 0 8) (by constructor <;> decide), .cpu .ret trivial]
  return parts.flatten ++ exit

theorem emitted : ∃ bs, image = .ok bs ∧ bs.length = 88 := ⟨_, rfl, rfl⟩

inductive Decoded where
  | cpu (i : XInstr)
  | input
  | and32
  | output

/-- Independent walk of the emitted stream. Delegate all ordinary instructions
to X64.dec and recognize just the three additional forms locally. -/
def walk : Nat → Nat → List Nat → Option (List (Nat × Decoded))
  | _, _, [] => some []
  | 0, _, _ => none
  | f+1, pc, bs => do
    let (ins, len) ← match bs with
      | 0xec :: _ => some (Decoded.input, 1)
      | 0xee :: _ => some (.output, 1)
      | 0x83 :: 0xe0 :: 0x20 :: _ => some (.and32, 3)
      | _ => (dec bs).map fun (i,n) => (.cpu i,n)
    return (pc, ins) :: (← walk f (pc+len) (bs.drop len))

/-- Offsets from the first byte. The four relative destinations are
84 (return), 76 (decrement), 79 (back edge), and 13 (loop head). -/
theorem decoded : ∃ bs, image = .ok bs ∧ walk 19 0 (bs.map UInt8.toNat) = some [
    (0,.cpu (.zero 8)), (3,.cpu (.movI 1 1)), (13,.cpu (.test 6)), (16,.cpu (.jz 62)),
    (22,.cpu (.movI 2 (base+5))), (32,.input), (33,.and32), (36,.cpu (.test 0)),
    (39,.cpu (.jz 31)), (45,.cpu (.movI 2 base)), (55,.cpu (.movR 0 7)), (58,.output),
    (59,.cpu (.movI 8 1)), (69,.cpu (.zero 6)), (71,.cpu (.jmp 3)), (76,.cpu (.subR 6 1)),
    (79,.cpu (.jmp (-71))), (84,.cpu (.movR 0 8)), (87,.cpu .ret)] := ⟨_, rfl, rfl⟩
end Target
end FormLang.Sys.KSerial
