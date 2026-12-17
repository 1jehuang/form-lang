import FormLang.Stage2.HostedCompileAssembleRun
import FormLang.Stage2.RegisterGuestNative

/-!
# Slot 23, from `language` to `raw` or `halt`

`raw` is the silent language-1 bypass. For language 2, `run` is total in the
reply RAM. These corollaries phrase its outcome in terms of the same packet
reader used at slot 8's return. In particular `success` does not require an
ISA image or an assumption about what the Sys compiler will do next.
-/
namespace FormLang.Stage2.HostedCompile.Assemble
open SelfHost SelfHost.Stage1 ProofDriver
open HostedProof (Reset Dispatch)

variable {s t : St} {g : RAM} {xs ws cs : List Nat}

/-- Every host location not written here is framed, including the old
program and jobs, the proof header, audit flag and compiler selector. -/
structure Ready (s t : St) (ws cs : List Nat) : Prop where
  n : t.regs R.n = cs.length
  p : t.regs R.p = cs.length
  q : t.regs R.q = 17825792 + ws.length
  left : t.regs R.left = ws.length
  pos : 0 < cs.length
  bound : cs.length ≤ 131072
  planBound : ws.length ≤ 65536
  regs : ∀ r, r ≠ R.p → r ≠ R.q → r ≠ R.left → r ≠ R.n → t.regs r = s.regs r
  status : t.mem 75 = 99
  port : t.mem 9999 = 8
  split : t.mem 8500000 = ws.length
  plan : At t.mem 8500003 ws
  text : At t.mem 3500000 cs
  same : ∀ a, a < 16777216 → a ≠ 75 → a ≠ 9999 → a ≠ 8500000 →
    (a < 8500003 ∨ 8500003 + ws.length ≤ a) → (a < 3500000 ∨ 3500000 + cs.length ≤ a) →
    t.mem a = s.mem a

namespace Ready
variable (h : Ready s t ws cs)
include h

theorem base : t.regs R.base = s.regs R.base := h.regs _ (by decide) (by decide) (by decide) (by decide)
theorem serial : t.regs R.serial = s.regs R.serial := h.regs _ (by decide) (by decide) (by decide) (by decide)
theorem image : t.regs R.image = s.regs R.image := h.regs _ (by decide) (by decide) (by decide) (by decide)
theorem kind : t.regs R.kind = s.regs R.kind := h.regs _ (by decide) (by decide) (by decide) (by decide)
theorem ext : t.regs R.ext = s.regs R.ext := h.regs _ (by decide) (by decide) (by decide) (by decide)

theorem low (a : Nat) (lo : a < 3500000) (diag : a ≠ 75) (off : a ≠ 9999) : t.mem a = s.mem a :=
  h.same a (by omega) diag off (by omega) (.inl (by omega)) (.inl lo)

theorem keep {a : Nat} (data : At s.mem a xs) (lo : 9999 < a) (hi : a + xs.length ≤ 3500000) :
    At t.mem a xs := At_frame data fun i le lt => h.low i (by omega) (by omega) (by omega)

end Ready

private theorem placed_status (s : St) (g : RAM) (ws ys : List Nat) :
    (placed s g ws ys).mem 75 = 99 := by
  change write (write (planMem s g) 8500003 ws) 3500000 ys 75 = _
  rw [write_out (.inl (by decide)),write_out (.inl (by decide))]
  rfl

private theorem ready (s : St) (xs : List Nat) (cut : g 524285 = ws.length)
    (size : g 524287 - g 524285 = cs.length) (pos : 0 < cs.length)
    (plan : ws.length ≤ 65536) (bound : cs.length ≤ 131072) :
    Ready s (placed (returned s xs g) g ws cs) ws cs := by
  let u := returned s xs g
  refine ⟨size,rfl,congrArg (17825792 + ·) cut,cut,pos,bound,plan,?_,placed_status _ _ _ _,?_,?_,
    write_preserves write_at (.inr (by omega)),write_at,?_⟩
  · intro r hp hq hl hn
    simp only [placed,withSize,withSplit,withTotal,returned,counter,setReg,serve,store,
      HostPort.setReg,HostPort.serve,HostPort.store,hp,hq,hl,hn,ite_false]
  · change write (write (planMem u g) 8500003 ws) 3500000 cs 9999 = _
    rw [write_out (.inl (by decide)),write_out (.inl (by decide))]
    rfl
  · change write (write (planMem u g) 8500003 ws) 3500000 cs 8500000 = _
    rw [write_out (.inr (by omega)),write_out (.inl (by decide))]
    exact cut
  · intro a lo diag off hdr outPlan outText
    change write (write (planMem u g) 8500003 ws) 3500000 cs a = _
    rw [write_out outText,write_out outPlan,planMem,Isa.upd,ite_eq_right hdr]
    change Isa.upd (Isa.upd u.mem 75 35) 75 99 a = _
    rw [Isa.upd,ite_eq_right diag,Isa.upd,ite_eq_right diag]
    exact returned_low _ _ _ lo off

/-- A successful packet already proves strict positivity of the Sys length.
The two list lengths are derived from its slices, not independent headers. -/
theorem packetFields (read : RegisterGuest.packet g = some (ws,cs)) :
    words g = ws ∧ text g = cs ∧ g 524285 = ws.length ∧
    g 524287 - g 524285 = cs.length ∧ 0 < cs.length := by
  dsimp only [RegisterGuest.packet] at read
  split at read
  · rename_i lt
    have pair : (words g,text g) = (ws,cs) := Option.some.inj read
    obtain ⟨w,c⟩ := Prod.mk.inj pair
    have size : g 524287 - g 524285 = cs.length := by rw [← c]; exact read_length.symm
    exact ⟨w,c,by rw [← w]; exact read_length.symm,size,by omega⟩
  · contradiction

/-- No well-formedness of the plan words is checked at this cursor. -/
theorem success (pre : Input s xs) (read : RegisterGuest.packet g = some (ws,cs))
    (plan : ws.length ≤ 65536) (bound : cs.length ≤ 131072)
    (bytes : ∀ c ∈ cs, 0 < c ∧ c ≤ 255) :
    ∃ t r d, Run B.language s B.raw t [r,d] ∧ Reset r ∧
      Dispatch 8 (write (fun _ => 0) 524288 xs) g d ∧ Ready s t ws cs := by
  obtain ⟨w,c,cut,size,pos⟩ := packetFields read
  obtain ⟨all,exit⟩ := validText bytes
  obtain ⟨r,d,path,reset,call⟩ := run pre g
  rw [result,ite_eq_right (show g 524287 ≠ 0 by omega),
    ite_eq_right (show ¬(g 524285 > 65536 ∨ g 524287 ≤ g 524285) by omega),
    ite_eq_right (show ¬g 524287 - g 524285 > 131072 by omega),w,c,all,exit] at path
  exact ⟨_,r,d,path,reset,call,ready s xs cut size pos plan bound⟩

theorem zero (pre : Input s xs) (bad : g 524287 = 0) :
    ∃ t r d, Run B.language s B.halt t [r,d] ∧ Reset r ∧
      Dispatch 8 (write (fun _ => 0) 524288 xs) g d ∧ t.mem 75 = 35 := by
  obtain ⟨r,d,path,reset,call⟩ := run pre g
  rw [result,ite_eq_left bad] at path
  exact ⟨_,r,d,path,reset,call,rfl⟩

def Valid (g : RAM) : Prop :=
  ∃ ws cs, RegisterGuest.packet g = some (ws,cs) ∧ ws.length ≤ 65536 ∧
    cs.length ≤ 131072 ∧ ∀ c ∈ cs, 0 < c ∧ c ≤ 255

/-- A nonzero total alone never authorizes `raw`. This covers excessive
plan or text lengths, nonpositive remainders and both bad-byte branches. -/
theorem malformed (pre : Input s xs) (nz : g 524287 ≠ 0) (bad : ¬ Valid g) :
    ∃ t r d, Run B.language s B.halt t [r,d] ∧ Reset r ∧
      Dispatch 8 (write (fun _ => 0) 524288 xs) g d ∧ t.mem 75 = 99 := by
  obtain ⟨r,d,path,reset,call⟩ := run pre g
  rw [result,ite_eq_right nz] at path
  by_cases hdr : g 524285 > 65536 ∨ g 524287 ≤ g 524285
  · rw [ite_eq_left hdr] at path
    exact ⟨_,r,d,path,reset,call,rfl⟩
  rw [ite_eq_right hdr] at path
  by_cases big : g 524287 - g 524285 > 131072
  · rw [ite_eq_left big] at path
    exact ⟨_,r,d,path,reset,call,rfl⟩
  have exit : textExit (text g) = B.halt := by
    apply ite_eq_right
    intro ok
    have cut : g 524285 < g 524287 := by omega
    have read : RegisterGuest.packet g = some (words g,text g) := by
      simp only [RegisterGuest.packet,ite_eq_left cut]
      rfl
    exact bad ⟨_,_,read,by rw [words,read_length]; omega,by rw [text,read_length]; omega,
      fun c h => of_decide_eq_true (List.all_eq_true.mp ok c h)⟩
  rw [ite_eq_right big,exit] at path
  exact ⟨_,r,d,path,reset,call,placed_status _ _ _ _⟩

end FormLang.Stage2.HostedCompile.Assemble
