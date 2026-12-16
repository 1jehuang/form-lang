import FormLang.Stage2.LinuxExecAccess

/-! A single simulation rule for *every* fetched record in an accepted
no-port module, including dynamically rejected memory accesses. Entry,
slot bytes, register indices, relative immediates and both target bounds
come from the ELF decoder. Neither a successful Form step nor a successful
machine step is required as input. -/
namespace FormLang.Stage2.LinuxExec
open Artifact (Bytes)
open LinuxSeed
open Isa (Instr MSt)

/-- A physical module boundary recovered from the entry table. The public
constructor theorem needs just decoding, extraction, and the guest ID test. -/
structure Guest (bs : Bytes) (id start : Nat) (code : List Instr) : Prop where
  noPort : id < 20
  embedded : ∃ b pre, decode bs = some b ∧ Embedded bs b pre ⟨id,code⟩ ∧ start = offset pre

variable {bs : Bytes} {id start : Nat} {code : List Instr} {pc : Int} {i : Instr}
  {w : Window} {initial x : State} {s : MSt}

theorem guest {b} (file : decode bs = some b) (get : extract bs id = some code)
    (noPort : id < 20) : ∃ start, Guest bs id start code := by
  obtain ⟨pre,post,order⟩ := List.append_of_mem ((extract_exact file).mp get)
  exact ⟨_,noPort,b,pre,file,embedded file order,rfl⟩

theorem Guest.address (g : Guest bs id start code) : LinuxSeed.address bs id = some (imageBase+start) := by
  obtain ⟨b,pre,_,e,rfl⟩ := g.embedded
  exact e.address

theorem Guest.ret (g : Guest bs id start code) : Block bs (place start code.length) [.ret] := by
  obtain ⟨b,pre,_,e,rfl⟩ := g.embedded
  exact return_block e

theorem Guest.fetched (g : Guest bs id start code) (f : Isa.fetch code pc = some i) :
    supported i = true ∧ inRange pc.toNat code.length i = true ∧
    2560 ≤ place start pc ∧ place start pc + 40 ≤ bs.length ∧ place start pc < 6400000 ∧
    Block bs (place start pc) (ops (place start pc) i) := by
  obtain ⟨b,pre,file,e,rfl⟩ := g.embedded
  obtain ⟨_,lt,read⟩ := Isa.fetch_some f
  rw [List.getElem?_eq_getElem lt, Option.some.injEq] at read
  subst i
  have host : (Module.mk id code).host = false := by
    simp [Module.host, Nat.not_le_of_lt g.noPort]
  have inst := e.instruction pc.toNat lt
  simp only [host] at inst
  obtain ⟨ok,range,lo,len,wire⟩ := inst
  have stop := Nat.le_trans e.stop.1 e.stop.2
  have cap : bs.length ≤ 6400000 := by
    rw [(sections file).file]; exact (decode_exact.mp file).1.bounds.2.1
  exact ⟨ok,range,lo,Nat.le_trans len stop,by unfold place; omega,block lo ok wire⟩

/-- The mathematical Form PC, including for a memory operation whose normal
successor would be the following record. -/
def next (pc : Int) (s : MSt) (i : Instr) := (Isa.stepI i pc s).1

def effect (s : MSt) : Instr → MSt
  | .basic b => AffineGuest.act b s
  | _ => s

def allowed (s : MSt) : Instr → Bool
  | .basic (.ld _ a) | .basic (.st a _) => decide (s.regs a < guestWords)
  | _ => true

/-- Count to the next slot or `bad`. The final RET, or the two exit
setup instructions, are counted separately. This is not a cycle bound. -/
def ticks (s : MSt) : Instr → Nat
  | .basic (.li ..) => 13
  | .basic (.add ..) => 6
  | .basic (.sub ..) => 8
  | .basic (.ld ..) => 10
  | .basic (.st a _) => if s.regs a < guestWords then 6 else 7
  | .basic .fence => 2
  | .bz a _ => if s.regs a = 0 then 10 else 11
  | .jmp _ => 16
  | _ => 0

theorem ticks_bounds (ok : supported i = true) (s : MSt) : 2 ≤ ticks s i ∧ ticks s i ≤ 16 := by
  cases i with
  | basic b => cases b <;> first | contradiction | (simp [ticks]; done) | (rw [ticks]; split <;> decide)
  | bz => rw [ticks]; split <;> decide
  | jmp => rw [ticks]; decide

theorem Guest.range (g : Guest bs id start code) (f : Isa.fetch code pc = some i) (s : MSt) :
    0 ≤ next pc s i ∧ next pc s i ≤ code.length := by
  obtain ⟨nonneg,lt,_⟩ := Isa.fetch_some f
  have target := (g.fetched f).2.1
  cases i with
  | basic => simp only [next, Isa.stepI]; omega
  | bz => simp only [next, Isa.stepI, inRange, decide_eq_true_eq] at target ⊢; split <;> omega
  | jmp => simp only [next, Isa.stepI, inRange, decide_eq_true_eq] at target ⊢; omega

/-- Successful paths update the exact represented cells. Both failing
paths preserve the entire input memory, not just the observed words. -/
theorem Guest.record (g : Guest bs id start code) (f : Isa.fetch code pc = some i)
    (rel : Rel w initial s x) :
    if allowed s i then
      Reaches bs w initial (place start pc) x (place start (next pc s i)) (effect s i) (ticks s i)
    else Reject bs w initial (place start pc) x s (ticks s i) := by
  obtain ⟨ok,range,lo,_,hi,wire⟩ := g.fetched f
  have nonneg := (Isa.fetch_some f).1
  cases i with
  | basic b =>
    simp only [next, Isa.stepI, place_next start nonneg, effect]
    cases b with
    | li a v =>
      simp only [supported, decide_eq_true_eq] at ok
      exact wire.literal rel ok.1 ok.2
    | add a b c =>
      simp only [supported, decide_eq_true_eq] at ok
      exact wire.add rel ok.1 ok.2.1 ok.2.2
    | sub a b c =>
      simp only [supported, decide_eq_true_eq] at ok
      exact wire.sub rel ok.1 ok.2.1 ok.2.2
    | ld a b =>
      simp only [supported, decide_eq_true_eq] at ok
      simp only [allowed,decide_eq_true_eq]
      exact wire.ld lo hi rel ok.1 ok.2
    | st a b =>
      simp only [supported, decide_eq_true_eq] at ok
      have run := wire.st lo hi rel ok.1 ok.2
      simp only [allowed,decide_eq_true_eq,ticks]
      split <;> rename_i cond <;> simp only [cond, ite_true, ite_false] at run ⊢ <;> exact run
    | fence => exact wire.fence rel
    | ldw | stw => contradiction
  | bz a d =>
    simp only [supported,inRange,decide_eq_true_eq] at ok range
    exact wire.bz rel ok.1 ok.2 nonneg (by omega)
  | jmp d =>
    simp only [supported,inRange,decide_eq_true_eq] at ok range
    exact wire.jmp rel ok nonneg (by omega)

theorem Guest.advance (g : Guest bs id start code) (f : Isa.fetch code pc = some i)
    (rel : Rel w initial s x) (ok : allowed s i = true) :
    Reaches bs w initial (place start pc) x (place start (next pc s i)) (effect s i) (ticks s i) := by
  simpa only [ok, ite_true] using g.record f rel

end FormLang.Stage2.LinuxExec
