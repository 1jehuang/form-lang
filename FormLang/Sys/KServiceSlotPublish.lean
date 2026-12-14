import FormLang.Sys.KServiceSlotLayout

/-! Byte-level publication under the mailbox's serialized, one-uptime contract.
The ticket is a retained word, not part of the 271-byte image. These are
canonical values, not a guarantee about physical writes or their ordering. -/
namespace FormLang.Sys.KServiceSlotPublish
open KServiceMailbox KServiceSlotLayout KServiceABI

/-- The only readable image has a two-byte payload and 266 zero slack bytes. -/
theorem read_image {d i n p} :
    read d i = some (n,p) ↔ ticket d i = n ∧
      encode (slot d i) = [3,2,0,p.1,p.2] ++ List.replicate 266 0 := by
  have image : encode (.ready p) = [3,2,0,p.1,p.2] ++ List.replicate 266 0 := by
    simp only [KServiceSlotLayout.encode,tag,payload,List.length_cons,List.length_nil,
      List.cons_append,List.nil_append]
    rfl
  rw [← image]
  constructor
  · intro h
    cases e : slot d i <;> simp [KServiceMailbox.read,e] at h
    exact ⟨h.1, congrArg (fun q => encode (.ready q)) h.2⟩
  · rintro ⟨tk,img⟩
    simp [KServiceMailbox.read,injective img,tk]

/-- Arbitrary interleavings preserve both the full image and the ticket up
through every prefix not containing the matching release. -/
theorem stable {d i n p} (h : read d i = some (n,p)) (es : List Event)
    (keep : Event.release i n ∉ es) :
    ticket (es.foldl act d) i = ticket d i ∧
    encode (slot (es.foldl act d) i) = encode (slot d i) := by
  obtain ⟨tk,img⟩ := read_image.mp h
  rw [tk,img]
  exact read_image.mp (retained h es keep)

/-- From the poll committing this response until its release, even a wrong
acknowledgement leaves the entire device unchanged. -/
theorem published_until {d i p t} (ok : advance d.words (inbox d) = some (i,p,t))
    (es : List Event) (keep : Event.release i (ticket (service d) i) ∉ es) :
    let u := es.foldl act (service d)
    ticket u i = ticket (service d) i ∧
    encode (slot u i) = [3,2,0,p.1,p.2] ++ List.replicate 266 0 ∧
    ∀ m, m ≠ ticket (service d) i → ack u i m = none ∧ act u (.release i m) = u := by
  have h := retained (published ok) es keep
  obtain ⟨tk,img⟩ := read_image.mp h
  refine ⟨tk,img,fun m ne => ?_⟩
  have failed := (held h .overflow m).2.2 ne
  exact ⟨failed, by simp [act,failed]⟩

private theorem put_ticket (d i j v) : ticket (put d j v) i = ticket d i := by
  cases j <;> rfl

/-- While unreadable, the present counter cannot authorize a future release:
only the first local commit can make the slot readable, and it spends a ticket. -/
private theorem retired {d i} (h : read d i = none) (es : List Event) :
    ack (es.foldl act d) i (ticket d i) = none := by
  induction es generalizing d with
  | nil => simp [ack,h]
  | cons e es ih =>
    simp only [List.foldl_cons]
    have host (j v) (hv : ∀ p, v ≠ Slot.ready p) :
        ack (es.foldl act (put d j v)) i (ticket d i) = none := by
      rw [← put_ticket d i j v]
      apply ih
      by_cases eq : i = j
      · subst j
        rw [KServiceMailbox.read,written]
        cases v with
        | ready p => exact False.elim (hv p rfl)
        | _ => rfl
      · simpa only [KServiceMailbox.read,peer d j i v eq,put_ticket] using h
    cases e with
    | offer j x =>
      cases a : slot d j <;> simp [act,submit,a,ih h,host j (.pending x) (by simp)]
    | release j m =>
      cases a : read d j with
      | none => simpa [act,ack,a] using ih h
      | some v =>
        by_cases eq : m = v.1
        · simpa [act,ack,a,eq] using host j .empty (by simp)
        · simpa [act,ack,a,eq] using ih h
    | poll =>
      change ack (es.foldl act (service d)) i _ = none
      cases ok : advance d.words (inbox d) with
      | none => simpa [service,ok] using ih h
      | some v =>
        obtain ⟨j,q,t⟩ := v
        by_cases eq : i = j
        · subst j; exact stale ok es
        have tk : ticket (service d) i = ticket d i := by
          apply UInt64.toNat_inj.mp
          simpa [eq] using debit ok i
        rw [← tk]
        apply ih
        have same : slot (service d) i = slot d i := by
          rw [service,ok]; exact peer _ _ _ _ eq
        simpa only [KServiceMailbox.read,same,tk] using h

/-- A matching acknowledgement clears header, payload and padding. No later
history can resurrect that ticket, even if the same reply is published again. -/
theorem release {d i n p} (h : read d i = some (n,p)) :
    let u := act d (.release i n)
    ack d i n = some u ∧ encode (slot u i) = List.replicate 271 0 ∧
    ∀ es : List Event, ack (es.foldl act u) i n = none := by
  have ok := (held h .overflow n).2.1.mpr rfl
  have tk := (read_image.mp h).1
  simp only [act,ok,Option.getD_some,written]
  refine ⟨trivial,rfl,fun es => ?_⟩
  rw [← tk, ← put_ticket d i i .empty]
  exact retired (by simp [KServiceMailbox.read]) es

end FormLang.Sys.KServiceSlotPublish
