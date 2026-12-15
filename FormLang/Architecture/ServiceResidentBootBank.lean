import FormLang.Sys.KResidentFraming
import FormLang.Architecture.ServiceResidentAdmission
import FormLang.Architecture.ServiceResidentCallsLive

/-!
# Resident bank at cold entry

Use the resident ELF's decoded PT_LOADs over arbitrary RAM. The vector,
caller stack and valid header are projected live-ins, not execution of a
boot path, the UART reader, the controller or the scheduler.
-/
namespace FormLang.Architecture.ServiceResidentWitnessElf.BootBank
open Backend.X64
open BootByteWalk (Bytes readLE word)
open ServicePilotLoadedRun (load installed)
open ServiceResidentCalls (initial)
open ServiceResidentStage (Ready)
open Scrub.Low (byte)

/-- The BSS ends just after the last packed slot, before the controller
load. Neither the controller nor the guest load overwrites these bytes. -/
private theorem bss {b : ByteArray} (ok : ServiceResidentImage.check b) (ram : Bytes)
    (a n : Nat) (lo : 0x117000 ≤ a) (hi : a+n ≤ 0x11d1f0) :
    readLE (load b ram) a n = 0 := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    obtain ⟨pages,layout,_⟩ := ServiceResidentImage.parts ok
    simp only [ServiceResidentImage.layout,decide_eq_true_eq] at layout
    have clear : load b ram a = 0 := by
      simp only [load,(ServiceResidentPages.decoded pages).1,List.foldl_cons,List.foldl_nil,installed]
      rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left (by omega),ite_eq_right (by omega)]
    rw [readLE,clear,ih _ (by omega) (by omega)]
    rfl

/-- The vector occupies the first BSS word. Subsequent words, including
both ticket words and every disabled account, have no initial-RAM premise. -/
theorem cold_word (ram : Bytes) (x : XSt) (a : Nat) (lo : 0x117008 ≤ a)
    (hi : a+8 ≤ 0x11d1f0) : (initial resident ram x).m.mem a = 0 := by
  have keep : (initial resident ram x).m.mem a = word (load resident ram) a :=
    ite_eq_right (show a ≠ 0x117000 by omega)
  exact keep.trans (bss resident_image ram a 8 (by omega) hi)

theorem cold_slot (ram : Bytes) (x : XSt) (i : Nat) (hi : i < 16) (d : Nat) (hd : d < 271) :
    byte (initial resident ram x) (Admission.start i + d) = 0 := by
  rw [byte,cold_word ram x _ (by unfold cell Admission.start; omega)
    (by unfold cell Admission.start; omega)]
  simp [Isa.getB]

theorem cold_ready (ram : Bytes) (x : XSt) : Ready ((initial resident ram x).set RSP 0x11af90) := by
  have live := ServiceResidentCalls.boot resident_pages ram x
  refine ⟨?_,live.peer,live.vector,?_,?_,?_⟩
  · exact live.source.transport (fun _ _ => rfl) rfl
  all_goals rw [set_r,ite_eq_left rfl] <;> decide

open Sys.KResident (Header Store bank owners)

/-- Project only supplied rows. Tail first implements first-match lookup,
even though a valid header never repeats an owner. -/
private def rows (m : Nat → Nat) : Store → Nat → Nat
  | [], a => m a
  | (i,v)::xs, a =>
    if a = 0x11b800 + 16*i then v.epoch
    else if a = 0x11b808 + 16*i then v.fuel
    else rows m xs a

private theorem outside (m : Nat → Nat) (xs : Store)
    (bounded : ∀ i ∈ xs.map Prod.fst, i < 16) (a : Nat)
    (ha : a < 0x11b800 ∨ 0x11b900 ≤ a) : rows m xs a = m a := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    obtain ⟨i,v⟩ := p
    have hi := bounded i (by simp)
    rw [rows,ite_eq_right (by omega),ite_eq_right (by omega)]
    exact ih fun j hj => bounded j (by simp [hj])

private theorem balance (m : Nat → Nat) (xs : Store) (i : Nat)
    (e : m (0x11b800 + 16*i) = 0) (f : m (0x11b808 + 16*i) = 0) :
    Sys.KService.Account.mk (rows m xs (0x11b800 + 16*i))
      (rows m xs (0x11b808 + 16*i)) = bank xs i := by
  induction xs with
  | nil => simp [rows,e,f,bank]
  | cons p xs ih =>
    obtain ⟨j,v⟩ := p
    by_cases eq : i = j
    · subst j
      simp (disch := omega) [rows,bank]
    · rw [rows,rows,ite_eq_right (by omega),ite_eq_right (by omega),
        ite_eq_right (by omega),ite_eq_right (by omega),bank,List.lookup_cons,
        beq_eq_false_iff_ne.mpr eq]
      exact ih

private def project (x : XSt) (h : Header) : XSt :=
  let y := x.set RSP 0x11af90
  let mem := fun a => if a = 0x11b408 then h.nonce else rows y.m.mem h.accounts a
  { y with m := { y.m with mem := mem } }

def start (ram : Bytes) (x : XSt) (h : Header) : XSt :=
  project (initial resident ram x) h

structure Entry (ram : Bytes) (x : XSt) (h : Header) (y : XSt) : Prop where
  sp : y.r RSP = 0x11af90
  ready : Ready y
  count : ServicePilotRecurring.counter y = 0
  sequence : y.m.mem 0x11b400 = 0
  nonce : y.m.mem 0x11b408 = h.nonce
  held : Admission.Holds (bank h.accounts) y
  slots : ∀ i, i < 16 → ∀ d, d < 271 → byte y (Admission.start i + d) = 0
  frame : ∀ a, a ≠ 0x11b408 → (a < 0x11b800 ∨ 0x11b900 ≤ a) →
    y.m.mem a = (initial resident ram x).m.mem a
  text : ServicePilotLiveDecode.Text (load resident ram) y
  scheduler : ∀ a, 0x600000 ≤ a → y.m.mem a = word (load resident ram) a

private theorem project_frame {h : Header} (valid : h.Valid) (x : XSt)
    (a : Nat) (ne : a ≠ 0x11b408) (ha : a < 0x11b800 ∨ 0x11b900 ≤ a) :
    (project x h).m.mem a = x.m.mem a := by
  have bounded : ∀ i ∈ h.accounts.map Prod.fst, i < 16 := by
    rw [valid.ids]
    intro i hi
    exact List.mem_range.mp (List.mem_filter.mp hi).1
  simp only [project,ite_eq_right ne]
  exact outside _ _ bounded a ha

private theorem project_bank (h : Header) (x : XSt)
    (zero : ∀ a, 0x117008 ≤ a → a+8 ≤ 0x11d1f0 → x.m.mem a = 0) :
    Admission.Holds (bank h.accounts) (project x h) := by
  intro i hi
  change Sys.KService.Account.mk ((project x h).m.mem (0x11b800 + 16*i))
    ((project x h).m.mem (0x11b808 + 16*i)) = _
  simp only [project,ite_eq_right (show 0x11b800 + 16*i ≠ 0x11b408 by omega),
    ite_eq_right (show 0x11b808 + 16*i ≠ 0x11b408 by omega)]
  exact balance x.m.mem _ i (zero _ (by omega) (by omega))
    (zero _ (by omega) (by omega))

private theorem assemble {h : Header} (valid : h.Valid) (ram : Bytes) (x y : XSt)
    (init : y = initial resident ram x) (ready : Ready (y.set RSP 0x11af90))
    (zero : ∀ a, 0x117008 ≤ a → a+8 ≤ 0x11d1f0 → y.m.mem a = 0)
    (slots : ∀ i, i < 16 → ∀ d, d < 271 → byte y (Admission.start i + d) = 0)
    (intact : ∀ a, 0x200000 ≤ a → y.m.mem a = word (load resident ram) a) :
    Entry ram x h (project y h) := by
  have frame := project_frame valid y
  have high (a : Nat) (ha : 0x200000 ≤ a) :
      (project y h).m.mem a = word (load resident ram) a :=
    (frame a (by omega) (by omega)).trans (intact a ha)
  refine ⟨rfl,ready.transport rfl (fun a ha => frame a (by omega) (by omega)),
    ?_,?_,rfl,project_bank h y zero,?_,?_,fun a ha _ => high a ha,fun a ha => high a (by omega)⟩
  · exact (frame 0x117018 (by decide) (by decide)).trans (zero _ (by decide) (by decide))
  · exact (frame 0x11b400 (by decide) (by decide)).trans (zero _ (by decide) (by decide))
  · intro i hi d hd
    rw [byte,frame _ (by unfold cell Admission.start; omega) (by unfold cell Admission.start; omega)]
    exact slots i hi d hd
  · intro a ne ha
    exact (frame a ne ha).trans (congrArg (fun z : XSt => z.m.mem a) init)

theorem boot {h : Header} (valid : h.Valid) (ram : Bytes) (x : XSt) :
    Entry ram x h (start ram x h) := by
  exact assemble valid ram x (initial resident ram x) rfl (cold_ready ram x) (cold_word ram x)
    (cold_slot ram x) (fun a ha => (ServiceResidentCalls.boot resident_pages ram x).intact a (by omega) (by omega))

#print axioms boot
end FormLang.Architecture.ServiceResidentWitnessElf.BootBank
