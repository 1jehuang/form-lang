import FormLang.Stage2.SimdGuestTables
import FormLang.Stage2.ProofVectorLinux

/-!
# Counted host/guest handoff at slot 37

The source of the input is one verified scalar compiler RAM. `stage`
is the counted write on arbitrary dirty RAM, not an implementation proof
of the caller's copy loop or of the ABI's memory installation. No claim is
made that any of the input scratch or the temporary output survives.
-/
namespace FormLang.Stage2.SimdGuest
open Simd.Relocation Simd.Relocation.VectorPlan SelfHost SelfHost.Stage1
open Artifact (Bytes)
open ProofDriver (RAM Same write read)

variable {p : NamedVector.Program} {m dirty mem : RAM} {rows : List (List Nat)}
  {input image body : Bytes} {src : NamedParse.Bytes} {code : List Nat}

def stage (dirty : RAM) (ws : List Nat) (m : RAM) :=
  write dirty 8500000 (ProofVector.packet ws m)

/-- Unpack the very bytes passed by the verified reservation run. The two
transfer equalities force the fourth stream, including its terminal entry. -/
theorem packet_eq
    (posted : ProofVector.Staged p.records m p.text.length input rows code)
    (emit : Emission p.image (ProofVector.raw m) rows input image body) :
    ProofVector.packet p.records m = reservation p.image (ProofVector.raw m) :=
  Option.some.inj ((wordsOf_iff.mpr posted.transfer).symm.trans (wordsOf_iff.mpr emit.packed))

theorem staged (ok : NamedVector.Admitted src p)
    (posted : ProofVector.Staged p.records m p.text.length input rows code)
    (emit : Emission p.image (ProofVector.raw m) rows input image body)
    (same : Same mem (stage dirty p.records m)) :
    Input p.image (ProofVector.raw m) ∧ At mem 8500000 (reservation p.image (ProofVector.raw m)) := by
  refine ⟨⟨ok.checked.valid,NamedVector.scalar_operands ok.scalar.2.1,ok.capacity,
    ok.checked.edges,emit.scalar⟩,?_⟩
  rw [← packet_eq posted emit]
  apply At_frame (m := stage dirty p.records m) ProofDriver.write_at
  intro a _ ha
  exact same a (Nat.lt_of_lt_of_le ha (Nat.le_trans posted.room (by decide)))

theorem staged_startup (ok : NamedVector.Admitted src p)
    (posted : ProofVector.Staged p.records m p.text.length input rows code)
    (emit : Emission p.image (ProofVector.raw m) rows input image body) {s : St}
    (same : Same s.mem (stage dirty p.records m)) :
    ∃ t, Run B.entry s B.record t ∧ Started p.image (ProofVector.raw m) t := by
  obtain ⟨legal,packet⟩ := staged ok posted emit same
  exact startup legal packet

/-- Exactly the rows and the widened patched payload the caller can copy
back. The split and length are read from actual guest status cells. -/
def readRows (m : RAM) := read m 9000000 (m 524285)
def readPayload (m : RAM) := read m (9000000 + m 524285) (m 524287 - m 524285)

theorem Published.readback (pub : Published rows code mem) :
    readRows mem = rows.flatten ∧ readPayload mem = code := by
  obtain ⟨left,right⟩ := At_append.mp pub.output
  rw [readRows, readPayload, pub.split, pub.total, Nat.add_sub_cancel_left]
  exact ⟨ProofDriver.read_eq left, ProofDriver.read_eq right⟩

theorem Published.same (pub : Published rows code mem)
    (room : 9000000 + (rows.flatten ++ code).length ≤ LinuxSeed.guestWords)
    (eq : Same m mem) : Published rows code m :=
  ⟨At_frame pub.output (fun a _ ha => eq a (Nat.lt_of_lt_of_le ha room)),
    (eq _ (by decide)).trans pub.split, (eq _ (by decide)).trans pub.status,
    (eq _ (by decide)).trans pub.total⟩

theorem Input.output_room {q : List Row} {raw : List Nat} (h : Input q raw)
    (hit : compact q = some rows) :
    9000000 + (rows.flatten ++ patched q raw).length ≤ LinuxSeed.guestWords := by
  have size := h.valid.capacities h.capacity
  have bound := h.capacity
  rw [List.length_append, (compact_size hit).2, h.scalar.size.2, h.scalar.size.1, LinuxSeed.guestWords]
  omega

end FormLang.Stage2.SimdGuest
