import FormLang.Stage2.HostedCompileRun
import FormLang.Stage2.HostedProofPort
import FormLang.Stage2.HostedCompileLarge
import FormLang.Stage2.HostedCompileNormalizeCopy

/-! `compile.form` lines 221-242, on the kind-1 path. Both terminated sections
come from the slot 9 reply at `serial`. The caller saves them in host RAM,
resets the guest, selects the large arena and restores them before issuing
slot 16. No assumption is made about either the old guest scratch or the
contents of the slot 16 reply. -/
namespace FormLang.Stage2.HostedCompile.Normalize
open SelfHost SelfHost.Stage1 ProofDriver
open HostedProof (Guest Reset Dispatch reply guest_reply reply_low)
open Assemble (counter)

abbrev span (imp root : List Nat) := imp ++ 0 :: (root ++ [0])
abbrev input (imp root : List Nat) := Large.input 8500000 (span imp root)

structure Input (s : St) (imp root : List Nat) : Prop where
  base : s.regs R.base = 17301504
  serial : s.regs R.serial = 17825792
  budget : s.regs R.budget = 786432
  kind : s.regs R.kind = 1
  w : s.regs R.w = (span imp root).length
  mode : s.mem 12012 = 524288
  bound : (span imp root).length ≤ 786434
  data : At s.mem 17825792 (span imp root)

variable {s : St} {imp root : List Nat} {i : Nat}

theorem fields (imp root : List Nat) :
    input imp root 524284 = 524288 ∧ At (input imp root) 8500000 (span imp root) :=
  ⟨write_out (.inl (by decide : 524284 < 8500000)),write_at⟩

theorem room (bound : (span imp root).length ≤ 786434) :
    8500000 + (span imp root).length < LinuxSeed.guestWords := by
  unfold LinuxSeed.guestWords
  omega

/-- The word-size premise is only needed for the physical staging view,
not for the caller's path or the contents of the abstract request. -/
theorem fresh (bound : (span imp root).length ≤ 786434)
    (small : ∀ c ∈ span imp root, c < 2^64) :
    let m := (LinuxExec.view LinuxExec.Staging.window (Budget.start (input imp root))).mem
    m 524284 = 524288 ∧ At m 8500000 (span imp root) := by
  obtain ⟨large,data⟩ := Large.fields (by decide) (room bound) small
  exact ⟨large,(At_append.mp data).1⟩

theorem minimum (imp root : List Nat) : 2 ≤ (span imp root).length := by
  simp only [span,List.length_append,List.length_cons,List.length_nil]
  omega

theorem lastZero (h : Input s imp root) : s.mem (s.regs R.serial + s.regs R.w - 1) = 0 := by
  have tail := (At_cons.mp (At_append.mp h.data).2).2
  have last := (At_cons.mp (At_append.mp tail).2).1
  rw [h.serial,h.w,show 17825792 + (span imp root).length - 1 =
      17825792 + imp.length + 1 + root.length by
    simp only [span,List.length_append,List.length_cons,List.length_nil]
    omega]
  exact last

/-- Derive the guard on the very last word, not the separator, from the
copied sections. Either section can be empty. -/
theorem enter (h : Input s imp root) : Run B.resolved s B.save (counter s s.mem 0) [] := by
  have lower : 2 ≤ s.regs R.w := by rw [h.w]; exact minimum imp root
  have upper : s.regs R.w ≤ s.regs R.budget + 2 := by rw [h.w,h.budget]; exact h.bound
  have budget : s.regs R.budget + 2 < 2^64 := by rw [h.budget]; decide
  have cap : s.regs R.serial + s.regs R.w ≤ 17825792 + 786434 := by
    rw [h.serial,h.w]; exact Nat.add_le_add_left h.bound _
  have src : s.regs R.serial + s.regs R.w < 2^64 := by omega
  have rd : s.regs R.serial + s.regs R.w - 1 < 33554432 := by omega
  have kind : s.regs R.kind < 6 := by rw [h.kind]; decide
  refine Run.no (decide_eq_false (Nat.not_lt.mpr lower)) trivial trivial ?_
  refine Run.no (decide_eq_false (Nat.not_lt.mpr upper)) trivial ⟨trivial,trivial,budget⟩ ?_
  refine Run.no (decide_eq_false (fun ne => ne (lastZero h))) ⟨⟨⟨trivial,trivial,src⟩,trivial⟩,rd⟩ trivial ?_
  exact Run.no (decide_eq_false (Nat.not_le.mpr kind)) trivial trivial (Run.assign trivial (Run.label Run.refl))

def saved (s : St) (xs : List Nat) := write s.mem 800000 xs
def blank (s : St) (xs : List Nat) := reply (saved s xs) 1 (fun _ => 0)
def selected (s : St) (xs : List Nat) := Isa.upd (blank s xs) 17301500 524288
def destination (s : St) (n : Nat) :=
  setReg (setReg (setReg s R.p n) R.dst (s.regs R.base)) R.dst 25277216
def staged (s : St) (xs : List Nat) := write (selected s xs) 25277216 xs
def returned (s : St) (imp root : List Nat) (g : RAM) :=
  let xs := span imp root
  counter (destination s xs.length) (reply (staged s xs) 16 g) xs.length

theorem selected_low (s : St) (xs : List Nat) (lo : i < 16777216) (off : i ≠ 9999) :
    selected s xs i = saved s xs i := by
  rw [selected,Isa.upd,ite_eq_right (by omega),blank,reply_low _ _ _ lo off]

theorem selected_data (s : St) (xs : List Nat) (cap : xs.length ≤ 786434) :
    At (selected s xs) 800000 xs := by
  have data : At (saved s xs) 800000 xs := write_at
  refine At_frame data ?_
  intro a lo hi
  exact selected_low s xs (by omega) (by omega)

private theorem startRestore (t : St) : Run B.normalized t B.restore (setReg t R.p 0) [] :=
  Run.assign trivial (Run.label Run.refl)

private theorem selectLarge (t : St) :
    Run (B.after_231.drop 3) t B.restore (setReg (setReg t R.dst (16777216 + 8500000)) R.p 0) [] := by
  refine Run.assign ⟨trivial,trivial,show 16777216 + 8500000 < 2^64 by decide⟩ (Run.label ?_)
  exact startRestore _

private theorem choose (t : St) (miss : t.regs R.kind ≠ 5) :
    Run (B.after_231.drop 1) t B.restore
      (setReg (setReg (setReg t R.dst (t.regs R.base)) R.dst 25277216) R.p 0) [] := by
  refine Run.assign trivial (Run.no (decide_eq_false miss) trivial trivial ?_)
  exact selectLarge (setReg t R.dst (t.regs R.base))

theorem reset (s : St) (xs : List Nat) (base : s.regs R.base = 17301504)
    (kind : s.regs R.kind = 1) (mode : s.mem 12012 = 524288) :
    Run B.before_231 (counter s (saved s xs) xs.length) B.restore
      (counter (destination s xs.length) (selected s xs) 0)
      [⟨1,Isa.upd (saved s xs) 9999 1,blank s xs⟩] := by
  have addr : s.regs R.base - 4 = 17301500 := by rw [base]
  have large : blank s xs 12012 = 524288 := by
    rw [blank,reply_low _ _ _ (by decide) (by decide),saved,write_out (.inl (by decide)),mode]
  have miss : s.regs R.kind ≠ 5 := by rw [kind]; decide
  refine Run.call (blank s xs) ?_
  refine Run.store (show s.regs R.base - 4 ≠ 9999 by omega) ⟨trivial,trivial⟩
    ⟨trivial,show 12012 < 33554432 by decide⟩ (show s.regs R.base - 4 < 33554432 by omega) ?_
  change Run (B.after_231.drop 1) (counter s
    (Isa.upd (blank s xs) (s.regs R.base - 4) (blank s xs 12012)) xs.length) _ _ _
  rw [addr,large]
  exact choose (counter s (selected s xs) xs.length) miss

theorem request (s : St) (imp root : List Nat) :
    Guest (staged s (span imp root)) (input imp root) :=
  ((guest_reply (saved s (span imp root)) 1 (fun _ => 0)).upd 524284 524288).write
    8500000 (span imp root)

theorem invoke (h : Input s imp root) (g : RAM) :
    ∃ r d, Run B.resolved s B.after_242 (returned s imp root g) [r,d] ∧
      Reset r ∧ Dispatch 16 (input imp root) g d := by
  let xs := span imp root
  have pos : 0 < xs.length := Nat.lt_of_lt_of_le (by decide) (minimum imp root)
  have out := save s h.serial h.data h.w pos h.bound
  have back := restore (destination s xs.length) rfl (selected_data s xs h.bound) h.w pos h.bound
  refine ⟨_,_,Run.silentThen (enter h) (Run.silentThen out
    (Run.trans (reset s xs h.base h.kind h.mode) (Run.silentThen back ?_))),
    HostedProof.reset (saved s xs),HostedProof.dispatch (request s imp root) 16 g⟩
  exact Run.call (reply (staged s xs) 16 g) Run.refl

theorem low (s : St) (imp root : List Nat) (g : RAM) (hi : i < 16777216) (port : i ≠ 9999)
    (outside : i < 800000 ∨ 800000 + (span imp root).length ≤ i) :
    (returned s imp root g).mem i = s.mem i := by
  change reply (staged s (span imp root)) 16 g i = _
  rw [reply_low _ _ _ hi port,staged,write_out (.inl (by omega)),selected_low s _ hi port,
    saved,write_out outside]

structure Frame (s t : St) (g : RAM) : Prop where
  guest : Guest t.mem g
  base : t.regs R.base = 17301504
  serial : t.regs R.serial = 17825792
  kind : t.regs R.kind = 1
  image : t.regs R.image = s.regs R.image
  ext : t.regs R.ext = s.regs R.ext
  mode : t.mem 12012 = 524288
  internal : t.mem 131 = s.mem 131
  clear : t.mem 8500000 = s.mem 8500000
  audit : t.mem 79 = s.mem 79

theorem frame (h : Input s imp root) (g : RAM) : Frame s (returned s imp root g) g := by
  have cap := h.bound
  refine ⟨guest_reply _ _ _,h.base,h.serial,h.kind,rfl,rfl,?_,?_,?_,?_⟩
  · exact (low s imp root g (by decide : 12012 < 16777216) (by decide) (.inl (by decide))).trans h.mode
  · exact low s imp root g (by decide) (by decide) (.inl (by decide))
  · exact low s imp root g (by decide) (by decide) (.inr (by omega))
  · exact low s imp root g (by decide) (by decide) (.inl (by decide))

/-- The two events are issued in this order. The guest window after the
call is exactly the supplied reply, whose semantics are a separate obligation. -/
theorem run (h : Input s imp root) (g : RAM) :
    ∃ t r d, Run B.resolved s B.after_242 t [r,d] ∧ Reset r ∧
      Dispatch 16 (input imp root) g d ∧ Frame s t g := by
  obtain ⟨r,d,path,blank,call⟩ := invoke h g
  exact ⟨_,r,d,path,blank,call,frame h g⟩

end FormLang.Stage2.HostedCompile.Normalize
