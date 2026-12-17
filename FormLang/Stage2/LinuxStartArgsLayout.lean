import FormLang.Stage2.LinuxStartArgsRun

/-!
# `_start` to the resource CALL, with the exact three strings

`Layout` describes the projected RAM of the reached machine. The three
pointers are host **word** indices. Overwriting a pointer in a later
iteration or stopping just before a terminator would not satisfy this
postcondition. The resource sentinel is still just an untouched BSS word.
-/
namespace FormLang.Stage2.LinuxStart.Args
open Artifact (Bytes)
open HostPort
open LinuxExec (State)
open LinuxSeed (verify hostWords resourceWords hostText)

variable {bs prog src out s : Bytes} {w : Window} {x y z u v : State}

/-- All cells except the five header writes and the actual argument span. -/
def Untouched (prog src out : Bytes) (i : Nat) : Prop :=
  3 < i ∧ i ≠ 64 ∧ (i < 100000 ∨ endPos prog src out ≤ i)

structure Layout (prog src out : Bytes) (m : Nat → Nat) : Prop where
  argc : m 0 = 3
  status : m 64 = 1
  p1 : m 1 = 100000
  p2 : m 2 = next 100000 prog
  p3 : m 3 = next (next 100000 prog) src
  program : HostPath.Through m (m 1) prog
  source : HostPath.Through m (m 2) src
  target : HostPath.Through m (m 3) out
  fits : endPos prog src out ≤ 200000
  zero : ∀ i, i < hostWords → Untouched prog src out i → m i = 0
  sentinel : m (300000+(resourceWords hostText).length) = 0

/-- Nine initial instructions, five to open each argument, eight per byte
(including each NUL), three backward JMPs and the final CMP/JE. -/
def steps (prog src out : Bytes) := 9 + cost prog + cost src + cost out + 2

theorem steps_eq (prog src out : Bytes) : steps prog src out =
    53 + 8*(prog.length + src.length + out.length) := by unfold steps cost; omega

structure Result (bs : Bytes) (w : Window) (x : State) (prog src out : Bytes) (y : State) : Prop
    extends Pos w y 3 (endPos prog src out) where
  steps : Steps bs w.env 0x100 x 0x155 y (steps prog src out)
  cf : y.cf = false
  zf : y.zf = true
  frame : Frame w x y
  untouched : ∀ i, i < hostWords → Untouched prog src out i → (view w y).mem i = (view w x).mem i
  layout : Layout prog src out (view w y).mem

theorem Result.unique (h : Result bs w x prog src out y) (g : Result bs w x prog src out z) : y = z :=
  (h.steps.unique g.steps).2

/-- Only the words including the first NUL have to agree. -/
theorem through_frame {m n : Nat → Nat} {c : Nat} (h : HostPath.Through m c s)
    (same : ∀ i, c ≤ i → i < next c s → n i = m i) : HostPath.Through n c s := by
  induction s generalizing c with
  | nil => exact (same c (Nat.le_refl _) (Nat.lt_succ_self _)).trans h
  | cons b t ih =>
    rw [HostPath.Through] at h ⊢
    simp only [next,List.length_cons] at same
    exact ⟨(same c (by omega) (by omega)).trans h.1,h.2.1,
      ih h.2.2 fun i lo hi => same i (by omega) (by unfold next at hi; omega)⟩

private theorem unchanged (head : Header w x u) (one : Argument w u v 0 100000 prog)
    (two : Argument w v z 1 (next 100000 prog) src)
    (three : Argument w z y 2 (next (next 100000 prog) src) out)
    (i : Nat) (hi : i < hostWords) (free : Untouched prog src out i) :
    (view w y).mem i = (view w x).mem i := by
  unfold Untouched endPos next at free
  exact (three.away i hi (by omega) (by unfold next; omega)).trans
    ((two.away i hi (by omega) (by unfold next; omega)).trans
      ((one.away i hi (by omega) (by unfold next; omega)).trans (head.away i hi (by omega) (by omega))))

private theorem strings (one : Argument w u v 0 100000 prog)
    (two : Argument w v z 1 (next 100000 prog) src)
    (three : Argument w z y 2 (next (next 100000 prog) src) out)
    (fits : endPos prog src out ≤ 200000) :
    HostPath.Through (view w y).mem 100000 prog ∧
    HostPath.Through (view w y).mem (next 100000 prog) src ∧
    HostPath.Through (view w y).mem (next (next 100000 prog) src) out := by
  unfold endPos next at fits
  refine ⟨through_frame one.words ?_,through_frame two.words ?_,three.words⟩
  · intro i lo hi
    unfold next at hi
    have small : i < hostWords := by unfold hostWords; omega
    exact (three.away i small (by omega) (.inl (by unfold next; omega))).trans
      (two.away i small (by omega) (.inl hi))
  · intro i lo hi
    unfold next at lo hi
    exact three.away i (by unfold hostWords; omega) (by omega) (.inl hi)

private theorem sentinel (ok : verify bs = true) {m : Nat → Nat}
    (zero : ∀ i, i < hostWords → Untouched prog src out i → m i = 0)
    (fits : endPos prog src out ≤ 200000) : m (300000+(resourceWords hostText).length) = 0 := by
  obtain ⟨b,shipped,_⟩ := LinuxSeed.verify_iff.mp ok
  have count := shipped.valid.count
  rw [← shipped.resources]
  exact zero _ (by unfold hostWords; omega) ⟨by omega,by omega,.inr (by omega)⟩

private theorem layout (ok : verify bs = true) (h : Initial w x prog src out)
    (head : Header w x u) (one : Argument w u v 0 100000 prog)
    (two : Argument w v z 1 (next 100000 prog) src)
    (three : Argument w z y 2 (next (next 100000 prog) src) out) :
    Layout prog src out (view w y).mem := by
  have keep (i : Nat) (hi : i < 100000) (ne : i ≠ 3) :=
    three.away i (by unfold hostWords; omega) ne (.inl (by unfold next; omega))
  have prev (i : Nat) (hi : i < 100000) (ne : i ≠ 3) (ne' : i ≠ 2) :=
    (keep i hi ne).trans (two.away i (by unfold hostWords; omega) ne' (.inl (by unfold next; omega)))
  have both (i : Nat) (hi : i < 100000) (ne : i ≠ 3) (ne' : i ≠ 2) (ne'' : i ≠ 1) :=
    (prev i hi ne ne').trans (one.away i (by unfold hostWords; omega) ne'' (.inl hi))
  have p1 := (prev 1 (by decide) (by decide) (by decide)).trans one.ptr
  have p2 := (keep 2 (by decide) (by decide)).trans two.ptr
  have p3 := three.ptr
  have zero (i : Nat) (hi : i < hostWords) (free : Untouched prog src out i) :=
    (unchanged head one two three i hi free).trans (h.bss i hi)
  obtain ⟨a,b,c⟩ := strings one two three h.fits
  exact ⟨(both 0 (by decide) (by decide) (by decide) (by decide)).trans head.argc,
    (both 64 (by decide) (by decide) (by decide) (by decide)).trans head.status,
    p1,p2,p3,by rw [p1]; exact a,by rw [p2]; exact b,by rw [p3]; exact c,
    h.fits,zero,sentinel ok zero h.fits⟩

/-- From the real process stack to the first CALL, before executing it.
No initial register contents except RSP and DF, predicted instruction
outcome, or correspondence to a separately supplied RAM are required. -/
theorem start (ok : verify bs = true) (stack : Stack w) (h : Initial w x prog src out) :
    ∃ y, Result bs w x prog src out y := by
  have fits := h.fits
  unfold endPos next at fits
  obtain ⟨u,enter,head⟩ := header ok stack h.sp h.df h.argc
  obtain ⟨v,load1,one⟩ := argument ok head.pos (by decide) (by decide) head.frame h.program
    (by unfold next; omega)
  have frame := head.frame.trans one.frame
  obtain ⟨z,load2,two⟩ := argument ok one.pos (by decide) (by unfold next; omega) frame h.source
    (by unfold next; omega)
  have more := frame.trans two.frame
  obtain ⟨y,load3,three⟩ := argument ok two.pos (by decide) (by unfold next; omega) more h.target h.fits
  have run := (((enter.trans load1).trans load2).trans load3).trans (finish ok three.pos)
  have p := three.pos
  exact ⟨y.setFlags false true,⟨⟨p.sp,p.base,p.limit,p.r8,p.df⟩,p.index,p.cursor⟩,
    run,rfl,rfl,more.trans three.frame,
    unchanged (y := y) head one two three,layout (y := y) ok h head one two three⟩

end FormLang.Stage2.LinuxStart.Args
