import FormLang.Sys.KResidentFraming
import FormLang.Architecture.ServiceResidentAdmission
import FormLang.Architecture.ServiceResidentStartup

/-! Project the received header on the state returned by both probes. Only
nonce, account rows and controller stack position change here. Nothing
reinstalls PT_LOAD contents or presumes life-time zeroing of the boot stack. -/
namespace FormLang.Architecture.ServiceResidentWitnessElf.BootBank
open Backend.X64
open BootByteWalk (Bytes word)
open ServicePilotLoadedRun (load)
open ServiceResidentStage (Ready)
open Scrub.Low (byte)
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

def start (x : XSt) (h : Header) : XSt :=
  let y := x.set RSP 0x11af90
  let mem := fun a => if a = 0x11b408 then h.nonce else rows y.m.mem h.accounts a
  { y with m := { y.m with mem := mem } }

private theorem rows_congr {m n : Nat → Nat} (xs : Store) (a : Nat)
    (eq : m a = n a) : rows m xs a = rows n xs a := by
  induction xs with
  | nil => exact eq
  | cons p xs ih =>
    obtain ⟨i,v⟩ := p
    rw [rows,rows,ih]

theorem start_congr {x y : XSt} (h : Header) (a : Nat) (eq : x.m.mem a = y.m.mem a) :
    (start x h).m.mem a = (start y h).m.mem a := by
  simp only [start]
  split
  · rfl
  · exact rows_congr h.accounts a eq

structure Entry (ram : Bytes) (x : XSt) (h : Header) (y : XSt) : Prop where
  sp : y.r RSP = 0x11af90
  ready : Ready y
  count : ServicePilotRecurring.counter y = 0
  sequence : y.m.mem 0x11b400 = 0
  nonce : y.m.mem 0x11b408 = h.nonce
  held : Admission.Holds (bank h.accounts) y
  slots : ∀ i, i < 16 → ∀ d, d < 271 → byte y (Admission.start i + d) = 0
  frame : ∀ a, a ≠ 0x11b408 → (a < 0x11b800 ∨ 0x11b900 ≤ a) →
    y.m.mem a = x.m.mem a
  text : ServicePilotLiveDecode.Text (load resident ram) y
  scheduler : ∀ a, 0x600000 ≤ a → y.m.mem a = word (load resident ram) a

theorem project_frame {h : Header} (valid : h.Valid) (x : XSt)
    (a : Nat) (ne : a ≠ 0x11b408) (ha : a < 0x11b800 ∨ 0x11b900 ≤ a) :
    (start x h).m.mem a = x.m.mem a := by
  have bounded : ∀ i ∈ h.accounts.map Prod.fst, i < 16 := by
    rw [valid.ids]
    intro i hi
    exact List.mem_range.mp (List.mem_filter.mp hi).1
  simp only [start,ite_eq_right ne]
  exact outside _ _ bounded a ha

private theorem project_bank (h : Header) (x : XSt)
    (zero : ∀ a, 0x11b020 ≤ a → a+8 ≤ 0x11d1f0 → x.m.mem a = 0) :
    Admission.Holds (bank h.accounts) (start x h) := by
  intro i hi
  change Sys.KService.Account.mk ((start x h).m.mem (0x11b800 + 16*i))
    ((start x h).m.mem (0x11b808 + 16*i)) = _
  simp only [start,ite_eq_right (show 0x11b800 + 16*i ≠ 0x11b408 by omega),
    ite_eq_right (show 0x11b808 + 16*i ≠ 0x11b408 by omega)]
  exact balance x.m.mem _ i (zero _ (by omega) (by omega))
    (zero _ (by omega) (by omega))

theorem boot {h : Header} {ram x} (valid : h.Valid) (armed : Startup.Armed ram x) :
    Entry ram x h (start x h) := by
  have frame := project_frame valid x
  have high (a : Nat) (ha : 0x200000 ≤ a) :
      (start x h).m.mem a = word (load resident ram) a :=
    (frame a (by omega) (by omega)).trans (armed.high a (by omega))
  have zero (a : Nat) (lo : 0x11b020 ≤ a) (hi : a+8 ≤ 0x11d1f0) : x.m.mem a = 0 :=
    (armed.high a lo).trans (ServiceResidentImage.bss resident_image ram a 8 (by omega) hi)
  have ready : Ready (x.set RSP 0x11af90) :=
    ⟨armed.source.transport (fun _ _ => rfl) rfl,armed.peer,armed.vector,
      by rw [set_r,ite_eq_left rfl]; decide,by rw [set_r,ite_eq_left rfl]; decide,
      by rw [set_r,ite_eq_left rfl]⟩
  refine ⟨rfl,ready.transport rfl (fun a ha => frame a (by omega) (by omega)),
    (frame _ (by decide) (by decide)).trans armed.zero,
    (frame _ (by decide) (by decide)).trans (zero _ (by decide) (by decide)),
    rfl,project_bank h x zero,?_,frame,fun a ha _ => high a ha,fun a ha => high a (by omega)⟩
  intro i hi d hd
  rw [byte,frame _ (by unfold cell Admission.start; omega) (by unfold cell Admission.start; omega),
    zero _ (by unfold cell Admission.start; omega) (by unfold cell Admission.start; omega)]
  simp [Isa.getB]

#print axioms start_congr
#print axioms project_frame
#print axioms boot
end FormLang.Architecture.ServiceResidentWitnessElf.BootBank
