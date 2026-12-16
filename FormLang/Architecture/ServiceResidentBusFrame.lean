import FormLang.Architecture.ServiceResidentBusCut

/-! Prefix certificate on the shared byte image. Includes marked tables, not
just a quiescent RAM, and distinguishes untrusted read answers from stores. -/
namespace FormLang.Architecture.ServiceResidentBus
open BootByteWalk (Bytes)

open ServiceResidentWipe ServiceResidentWipe.Scrub
open ServiceResidentWitnessElf
open ServiceResidentWitnessElf renaming resident → elf
open ServicePilotLiveDecode (bytes)
open ServiceResidentPages (Ready)

variable {w : Backend.X64.XSt} {pc k : Nat} {c ie : Bool} {m n : Bytes} {f : Sense}

open Hardware.ServiceDma (Reply)
open ServiceResidentDma (Separated walks requests)

/-- The quiet side permits table-access updates. The device side starts on
the original exterior. The two projections characterize every byte. -/
structure Frame (w : Backend.X64.XSt) (k : Nat) (q : List Pulse) (u : S) (m : Bytes)
    (rs : List Reply) : Prop where
  bound : ticks q ≤ k
  order : Prefix elf (bytes w) (ticks q) u
  memory : m = partialWipe elf (traffic w q).1 u.stores.length
  bytesAt : ∀ a, Safe a → m a = ram (bytes w) u.stores a
  textAt : Text m
  ready : Ready elf m
  maps : ∀ t a, Written a → ∃ L : X86.Leaf, (ServiceResidentPages.walk elf m t a).1 = some L ∧
    L.w ∧ L.u = false ∧ L.frame + a % 4096 = a
  separated : Separated (m,rs)
    ((walks (events q)).foldl (ServiceResidentPages.advance elf) (ram (bytes w) u.stores))
    (Hardware.ServiceDma.run (requests (events q)) (bytes w))
  early : ticks q ≤ k-10267 → u.probes = []
  late : k-10267 ≤ ticks q → m = wipe elf (traffic w q).1 ∧ Cleared m

private theorem compare {ws : List Nat} {q : List Pulse}
    (ready : Ready elf (bytes w)) (live : Ready elf (ram (bytes w) ws))
    (covered : ∀ a, Covers ws.reverse a → Written a) :
    Separated (ram (traffic w q).1 ws,(traffic w q).2)
      ((walks (events q)).foldl (ServiceResidentPages.advance elf) (ram (bytes w) ws))
      (Hardware.ServiceDma.run (requests (events q)) (bytes w)) := by
  rw [← commute ready covered (events q)]
  apply ServiceResidentDma.factor _ live (fun _ _ => rfl)
  intro a off
  have outside : ¬ Covers ws.reverse a := fun hit => off (safe_write (covered a hit)).1
  rw [ram,erase_exact, ite_eq_right outside]

theorem frame (p : Mapped w pc c k) {q : List Pulse} {u : S} {rs}
    (r : executeAt w pc ie f q = some (u,m,rs)) : Frame w k q u m rs := by
  obtain ⟨ran,rfl,rfl⟩ := cut p r
  obtain ⟨bound,pre,txt,live,early,_⟩ := p.every ran
  have part := (cover p ran).2.1
  have outside := invariant p.ready (events q)
  have same : Stable (ram (bytes w) u.stores) (ram (traffic w q).1 u.stores) := by
    intro a ha
    rw [ram,ram,erase_exact,erase_exact,outside a ha]
  have fresh : Ready elf (traffic w q).1 := (ServiceResidentDma.history p.ready (events q)).1
  have full := (same_pages Return.wipeCode).mpr fresh
  refine ⟨bound,pre,?_,same,text txt same,(mapped_prefix Return.wipeCode full part).1,
    mapped_walk Return.wipeCode full part,compare p.ready live (permitted Return.wipeCode part),early,?_⟩
  · rw [ram,pre.stores]; rfl
  intro le
  obtain ⟨n,t,g,_⟩ := p.guard ie (reader f (bytes w))
  have done := (g.cuts _ _ ran).2.2.2.2 le
  rw [done,ram,List.reverse_reverse]
  exact ⟨rfl,cleared Return.wipeCode _⟩

#print axioms frame
end FormLang.Architecture.ServiceResidentBus
