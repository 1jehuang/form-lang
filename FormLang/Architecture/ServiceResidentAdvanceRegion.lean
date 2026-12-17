import FormLang.Architecture.ServiceResidentAdvanceRun

namespace FormLang.Architecture.ServiceResidentWitnessElf.Advance
open Backend.X64
open ServicePilotLiveDecode (bytes)
open ServicePilotWirePoll (Status)
open ServiceResidentWipe
open Sys.KResident (Entry)
open Packet (Code)
open Sys.KReady.Progress (Call Invocation maskFlag Fragment Round)
open Sys.Kernel (CUR)
open Dispatch.Low (Stable Hit)
open Sys.KReady.X64 (addr)

/-- A selector may push only into the six private save cells, never into
its CALL slot. Its only possible write elsewhere is the ring cursor. -/
def Saves (a : Nat) := 0x11af58 ≤ a ∧ a < 0x11af88

def Closed (x y : XSt) := ∀ a, ¬ Saves a → a ≠ addr CUR → y.m.mem a = x.m.mem a

def Row (r : Nat) := ∃ i, i < 16 ∧ r = Sys.Kernel.rec i

structure Region (x : XSt) : Prop where
  stack : ∀ a, Saves a → ∀ w, Hit x.m a w
  ring : ∀ a, Scheduler.GP a → ∀ w, Hit x.m a w
  cur : Row (x.m.mem (addr CUR))
  link : ∀ r, Row r → Row (x.m.mem (addr (r+3)))

theorem Row.range {r} (h : Row r) : 64 ≤ r ∧ r < 128 := by
  obtain ⟨_,_,rfl⟩ := h
  unfold Sys.Kernel.rec Sys.Kernel.TT; omega

theorem Region.move {x y : XSt} (h : Region x) (st : Stable x y)
    (mem : Closed x y) (c : Row (y.m.mem (addr CUR))) : Region y := by
  refine ⟨fun a ha w => st.hit (h.stack a ha w), fun a ha w => st.hit (h.ring a ha w), c, ?_⟩
  intro r hr
  have := hr.range
  rw [mem _ (by unfold Saves addr Sys.KReady.X64.base; omega) (by unfold addr CUR; omega)]
  exact h.link r hr

theorem Region.same {x y : XSt} (h : Region x) (st : Stable x y)
    (mem : y.m.mem = x.m.mem) : Region y :=
  h.move st (fun a _ _ => congrFun mem a) (by rw [mem]; exact h.cur)

/-- Only the operands that will affect addressing need to be tracked.
Branch counters and the returned flag do not constrain confinement. -/
def saving (n : Nat) (x : XSt) := x.r RSP = 0x11af88 - 8*n ∧ x.r 6 = 64
def popping (n : Nat) (x : XSt) := x.r RSP = 0x11af58 + 8*(n-35)
def based (x : XSt) := x.r RSP = 0x11af58 ∧ x.r 6 = 64 ∧ x.r 15 = 0x600000
def indexed (x : XSt) := based x ∧ x.r 5 = CUR
def scanning (x : XSt) := indexed x ∧ Row (x.r 10) ∧ x.r 11 = 3

def Mark (n : Nat) (x : XSt) : Prop :=
  if n ≤ 6 then saving n x else if 35 ≤ n then popping n x else
  match n with
  | 7 => based x
  | 8 => indexed x
  | 9 => indexed x ∧ x.r 14 = addr CUR
  | 10 => indexed x ∧ Row (x.r 10)
  | 17 => scanning x ∧ x.r 2 = x.r 10 + 3
  | 18 => scanning x ∧ x.r 14 = addr (x.r 10 + 3)
  | 20 => scanning x ∧ x.r 1 = x.r 10 + 64
  | 21 => scanning x ∧ x.r 14 = addr (x.r 10 + 64)
  | 25 => scanning x ∧ x.r 14 = addr CUR
  | _ => scanning x

def Allowed (i : XInstr) (x : XSt) : Prop := match i with
  | .push _ => Saves (x.r RSP-8) ∧ Hit x.m (x.r RSP-8) true
  | .pop _ => Saves (x.r RSP) ∧ Hit x.m (x.r RSP) false
  | .ld _ r => Scheduler.GP (x.r r) ∧ Hit x.m (x.r r) false
  | .st r _ => x.r r = addr CUR ∧ Hit x.m (x.r r) true
  | _ => True

/-- Local certificate for a single generated instruction. At the final
RET, native readability and the actual return slot are checked separately. -/
def Rule (n : Nat) (i : XInstr) := ∀ {x : XSt}, Region x → Mark n x →
  Allowed i x ∧ Region (exec1 i x) ∧ Closed x (exec1 i x) ∧
  ∀ {q}, Backend.X64.next i n x = some q → Mark q.toNat (exec1 i x)

inductive Block : Nat → List XInstr → Prop where
  | nil {n} : Block n []
  | cons {n i is} : Rule n i → Block (n+1) is → Block n (i::is)

theorem plain {n : Nat} {i : XInstr} (ok : ∀ x, Allowed i x)
    (stable : ∀ x, Stable x (exec1 i x)) (mem : ∀ x, (exec1 i x).m.mem = x.m.mem)
    (h : ∀ {x : XSt}, Mark n x → ∀ {q}, Backend.X64.next i n x = some q →
      Mark q.toNat (exec1 i x)) : Rule n i := fun {x} r m =>
  ⟨ok x, r.same (stable x) (mem x), fun a _ _ => congrFun (mem x) a, h m⟩

#print axioms Region.move
#print axioms Region.same
#print axioms plain

end FormLang.Architecture.ServiceResidentWitnessElf.Advance
