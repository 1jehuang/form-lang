import FormLang.Stage2.HostedProofRun
import FormLang.Stage2.ProofDriverStatus

/-! Host and guest share one RAM on this path. Only its upper half may
change during a parser/checker dispatch or reset. The equalities below
are over the *entire* mapped guest region, not just a packet prefix. -/
namespace FormLang.Stage2.HostedProof
open ProofDriver ProofJobs

def Guest (m g : RAM) : Prop := ∀ i, i < 16777216 → m (16777216 + i) = g i

def overlay (m g : RAM) : RAM := fun i =>
  if 16777216 ≤ i ∧ i < 33554432 then g (i - 16777216) else m i

def reply (m : RAM) (cmd : Nat) (g : RAM) : RAM := overlay (Isa.upd m 9999 cmd) g

structure Reset (e : Event) : Prop where
  command : e.command = 1
  after : e.after = overlay e.before (fun _ => 0)

structure Dispatch (cmd : Nat) (x g : RAM) (e : Event) : Prop where
  command : e.command = cmd
  input : Guest e.before x
  after : e.after = overlay e.before g

variable {m g x : RAM} {i : Nat}

theorem Guest.low (pre : Guest m g) {k : Nat} (lt : k < 16777216) (v : Nat) :
    Guest (Isa.upd m k v) g := by
  intro j small
  rw [Isa.upd, ite_eq_right (by omega), pre j small]

theorem Guest.upd (pre : Guest m g) (k v : Nat) :
    Guest (Isa.upd m (16777216 + k) v) (Isa.upd g k v) := by
  intro j small
  simp only [Isa.upd,Nat.add_right_inj,pre j small]

theorem Guest.write (pre : Guest m g) (k : Nat) (w : Cells) :
    Guest (ProofDriver.write m (16777216 + k) w) (ProofDriver.write g k w) := by
  induction w generalizing m g k with
  | nil => exact pre
  | cons c cs ih =>
    rw [ProofDriver.write,ProofDriver.write,Nat.add_assoc]
    exact ih (pre.upd k c) (k+1)

theorem guest_overlay (m g : RAM) : Guest (overlay m g) g := by
  intro j small
  rw [overlay, ite_eq_left (by omega), Nat.add_sub_cancel_left]

theorem guest_reply (m cmd g) : Guest (reply m cmd g) g := guest_overlay _ _

theorem reply_low (m cmd g) (lt : i < 16777216) (off : i ≠ 9999) : reply m cmd g i = m i := by
  rw [reply,overlay,ite_eq_right (by omega),Isa.upd,ite_eq_right off]

theorem reset (m : RAM) : Reset ⟨1, Isa.upd m 9999 1, reply m 1 (fun _ => 0)⟩ := ⟨rfl,rfl⟩

theorem dispatch (input : Guest m x) (cmd : Nat) (g : RAM) :
    Dispatch cmd x g ⟨cmd, Isa.upd m 9999 cmd, reply m cmd g⟩ :=
  ⟨rfl,input.low (by decide) _,rfl⟩

/-- Scratch left by a previous parser is *not* assumed clear. The fresh
reset establishes the one implicitly zero status cell used by the parser. -/
theorem Guest.parser {w : Cells} (pre : Guest m (ProofDriver.write (fun _ => 0) 524288 w)) (sel : Nat) :
    Guest (Isa.upd (Isa.upd m 17301500 sel) 17301503 0) (load sel w) := by
  have zero : Isa.upd (Isa.upd (ProofDriver.write (fun _ => 0) 524288 w) 524284 sel) 524286 0 =
      Isa.upd (ProofDriver.write (fun _ => 0) 524288 w) 524284 sel := by
    funext i
    by_cases hi : i = 524286
    · subst i
      simp only [Isa.upd,ite_true,show (524286 : Nat) ≠ 524284 by decide,ite_false,
        write_out (show 524286 < 524288 ∨ 524288 + w.length ≤ 524286 from .inl (by decide))]
    · exact ite_eq_right hi
  dsimp only [load]
  rw [zero]
  exact (pre.upd 524284 sel).upd 524287 0

end FormLang.Stage2.HostedProof
