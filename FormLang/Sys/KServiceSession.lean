import FormLang.Sys.KServiceWire
import FormLang.Sys.KServiceLedger

/-!
# Wire sessions over the compiled service

The host authenticates `Frame.owner`, supplies the private staging arena required
by `KTrace.Call`, retains the bank between completed calls, and routes only the
owner's receipts. Malformed frames yield visible rejections but do not enter the
ledger. Neither timing nor scheduling is part of the observation.
-/
namespace FormLang.Sys.KServiceSession
open KService KInvoke

structure Frame where
  owner : Nat
  packet : List UInt8

def Frame.decode (f : Frame) := Wire.decode f.owner f.packet

theorem Frame.bounds {f : Frame} {q} (ok : f.decode = some q) :
    q.owner = f.owner ∧ Wire.Representable q ∧ f.packet.length ≤ 268 := by
  obtain ⟨owner, size, _⟩ := Wire.decode_iff.mp ok
  exact ⟨owner, size, Wire.packet_bound ok⟩

inductive Step (s : Bank) (f : Frame) : Response → Bank → Prop where
  | malformed (bad : f.decode = none) : Step s f .rejected s
  | decoded {q out} (ok : f.decode = some q) (call : KTrace.Call (s q.owner) q out) :
      Step s f out.1 (KTrace.update s q out.2)

theorem Step.total (s : Bank) (f : Frame) : ∃ r t, Step s f r t := by
  cases h : f.decode with
  | none => exact ⟨_, _, .malformed h⟩
  | some q =>
    obtain ⟨_, call⟩ := KTrace.Call.total (s q.owner) q
    exact ⟨_, _, .decoded h call⟩

theorem Step.refines {s f r t} (h : Step s f r t) :
    (r, t) = match f.decode with
      | none => (.rejected, s)
      | some q => applyOne engine s q := by
  cases h with
  | malformed bad => rw [bad]
  | decoded ok call => rw [ok, call.refines]; rfl

theorem Step.malformed_unchanged {s f r t} (h : Step s f r t) (bad : f.decode = none) :
    r = .rejected ∧ t = s := by simpa [bad] using h.refines

theorem Step.valid {s f r t q} (h : Step s f r t) (ok : f.decode = some q) :
    (r, t) = applyOne engine s q := by rw [h.refines, ok]

theorem Step.rejected_unchanged {s f t} (h : Step s f .rejected t) : t = s := by
  cases e : f.decode with
  | none => exact (h.malformed_unchanged e).2
  | some q =>
    have eq := h.valid e
    exact (congrArg Prod.snd eq).trans
      (KServiceLedger.rejected_unchanged s q (congrArg Prod.fst eq.symm))

/-- One tagged receipt per frame, including malformed submissions. -/
inductive Run : Bank → List Frame → List (Nat × Response) → Bank → Prop where
  | nil (s) : Run s [] [] s
  | cons {s f r t fs rs u} (step : Step s f r t) (rest : Run t fs rs u) :
      Run s (f :: fs) ((f.owner, r) :: rs) u

theorem Run.total (s : Bank) (fs : List Frame) : ∃ rs t, Run s fs rs t := by
  induction fs generalizing s with
  | nil => exact ⟨_, _, .nil s⟩
  | cons f fs ih =>
    obtain ⟨_, t, step⟩ := Step.total s f
    obtain ⟨_, _, rest⟩ := ih t
    exact ⟨_, _, .cons step rest⟩

theorem Run.final_bank {s fs rs t} (h : Run s fs rs t) :
    t = KServiceLedger.bank s (fs.filterMap Frame.decode) := by
  induction h with
  | nil => rfl
  | cons step _ ih =>
    rw [ih, List.filterMap_cons]
    cases step with
    | malformed bad => rw [bad]
    | decoded ok call => rw [ok, call.refines]; rfl

def view (i : Nat) (rs : List (Nat × Response)) (t : Bank) : List Response × Account :=
  ((rs.filter fun p => i == p.1).map Prod.snd, t i)

def frame (q : Request) : Frame := ⟨q.owner, Wire.encode q⟩

/-- A session of representable encodings is a compiled trace, with no extra
rejections inserted by the decoder. -/
theorem Run.encoded {s qs rs t} (h : Run s (qs.map frame) rs t)
    (fits : ∀ q ∈ qs, Wire.Representable q) (i : Nat) :
    KTrace.Trace i s qs (view i rs t) := by
  induction qs generalizing s rs with
  | nil => cases h; exact .nil _
  | cons q qs ih =>
    cases h with
    | cons step rest =>
      have ok : (frame q).decode = some q := Wire.decode_encode q (fits q (by simp))
      cases step with
      | malformed bad => rw [bad] at ok; contradiction
      | decoded eq call =>
        rw [ok] at eq
        cases eq
        have tr := KTrace.Trace.cons call (ih rest fun p hp => fits p (List.mem_cons_of_mem _ hp))
        by_cases e : i = q.owner <;> simpa [view, frame, KTrace.report, e] using tr

private def simulate (a : Account) : List Frame → List Response × Account
  | [] => ([], a)
  | f :: fs =>
    let out := match f.decode with
      | none => (Response.rejected, a)
      | some q => dispatch engine a q
    let tail := simulate out.2 fs
    (out.1 :: tail.1, tail.2)

private theorem purge {s fs rs t} (h : Run s fs rs t) (i : Nat) :
    view i rs t = simulate (s i) (fs.filter fun f => i == f.owner) := by
  induction h with
  | nil => rfl
  | @cons s f r t fs rs u step _ ih =>
    by_cases e : i = f.owner
    · subst i
      simp only [view, List.filter_cons, beq_self_eq_true, ↓reduceIte, List.map_cons,
        simulate] at ih ⊢
      cases step with
      | malformed bad => simp [bad, ← ih]
      | decoded ok call =>
        rw [call.refines] at ih ⊢
        simp only [ok, KTrace.update, (Frame.bounds ok).1, ↓reduceIte] at ih ⊢
        rw [← ih]
    · simp only [view, List.filter_cons, beq_eq_false_iff_ne.mpr e, Bool.false_eq_true,
        ↓reduceIte] at *
      cases step with
      | malformed => exact ih
      | decoded ok _ =>
        simp only [KTrace.update, (Frame.bounds ok).1, ite_eq_right e] at ih
        exact ih

theorem noninterference {i s t xs ys rs us a b}
    (left : Run s xs rs a) (right : Run t ys us b) (account : s i = t i)
    (visible : xs.filter (fun f => i == f.owner) = ys.filter (fun f => i == f.owner)) :
    view i rs a = view i us b := by
  rw [purge left, purge right, account, visible]

end FormLang.Sys.KServiceSession
