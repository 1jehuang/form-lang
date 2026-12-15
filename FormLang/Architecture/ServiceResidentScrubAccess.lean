import FormLang.Architecture.ServiceResidentScrubCore
import FormLang.Architecture.ServiceResidentScrubLoad

/-! Instruction fetch initially uses the decoded PT_LOAD image, or one unified
RAM carrying the same windows. The preservation obligation reaches every
store prefix, not only the final snapshot. -/
namespace FormLang.Architecture.ServiceResidentWipe.Scrub
open BootByteWalk (Bytes)

def image (initial : Bytes) : Bytes := ServicePilotLoadedRun.load ServiceResidentWitnessElf.resident initial

theorem image_text (initial : Bytes) : Text (image initial) := by
  obtain ⟨a,b,c⟩ := loaded initial
  exact ⟨a,b,c⟩

/-- Code is required only for histories occurring on the path. In particular
this says nothing about the behavior of a decoder at an unrelated PC. -/
def Intact (code : Source) (ws : List Nat) : Prop :=
  ∀ ys, (∃ xs, ws = xs ++ ys) → Text (code ys)

theorem Intact.smaller {code ws ys} (valid : Intact code ws) (part : ∃ xs, ws = xs ++ ys) :
    Intact code ys := by
  rintro zs ⟨suffix1,rfl⟩
  obtain ⟨suffix2,eq⟩ := part
  exact valid _ ⟨suffix2 ++ suffix1,by rw [eq,List.append_assoc]⟩

theorem chronology {ws ys : List Nat} (part : ∃ xs, ws.reverse = xs ++ ys) :
    ys.reverse = ws.take ys.length := by
  obtain ⟨xs,h⟩ := part
  have eq := congrArg List.reverse h
  rw [List.reverse_reverse,List.reverse_append] at eq
  rw [eq,← List.length_reverse (as := ys),List.take_left]

theorem intact {m b} (t : Text m) (h : check b) : Intact (ram m) (writes b).reverse := by
  intro ys part
  unfold ram
  rw [chronology part]
  exact t.kept h _

/-- Three ordered forward spans, independent of the initial memory. -/
def three (rev : List Nat) :=
  spanRev 0x111000 6656 (spanRev 0x107000 3072 (spanRev 0x600000 512 rev))

private theorem reversed (xs : List Nat) (a b c : Span) :
    (xs ++ targets [a,b,c]).reverse = c.visits.reverse ++ (b.visits.reverse ++
      (a.visits.reverse ++ xs.reverse)) := by
  simp only [targets,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.reverse_append,List.append_assoc]

theorem ordered_writes {b} (h : check b) : three scalar = (writes b).reverse := by
  rw [writes,decoded h]
  change _ = ([0x101128, 0x101130, 0x1010c4] ++ targets ranges).reverse
  rw [ranges,reversed]
  rfl

theorem ordered_reads {b} (h : check b) : three [] = (reads b).reverse := by
  rw [reads,decoded h]
  change _ = (targets ranges).reverse
  rw [← List.nil_append (targets ranges),ranges,reversed]
  rfl

theorem readback (b : ByteArray) (m : Bytes) :
    live m (writes b).reverse = memory (wipe b m) := by
  simp only [live,ram,List.reverse_reverse,wipe]

#print axioms image_text
#print axioms chronology
#print axioms intact
#print axioms ordered_writes
#print axioms ordered_reads
end FormLang.Architecture.ServiceResidentWipe.Scrub
