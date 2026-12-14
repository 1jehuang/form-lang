import FormLang.Backend.X64GuardEnv
import FormLang.Backend.X64GuardBase

/-! GP-relative fixed-pointer images under foreign writes to arbitrary
physical memory. Each foreign physical update reappears in the source as the
GP-view of the new memory, so a peer storing into a shared cell that the code
addresses through a pointer home is visible to the source at the same word. -/
namespace FormLang.Backend.X64.TsoCfg.Base.Env
open Sys.Tso Control.Fence GuardEnv
open TsoRefine (va liftQ view)

private theorem unbase {gp ptr s p ps xs} (rel : Link gp ptr s p)
    (tr : Prefix.Trace SourceStep p ps) (aligned : Prefix.Aligned Homes.Observes ps xs) :
    ∃ ss, Prefix.Trace SourceStep s ss ∧ Prefix.Aligned (Observes gp ptr) ss xs := by
  induction tr generalizing s xs with
  | stop =>
    cases aligned with
    | cons h rest => cases rest; exact ⟨_,.stop _,.cons ⟨_,rel,h⟩ .nil⟩
  | @next a b bs event _ ih =>
    cases aligned with
    | cons h rest =>
      rcases event with (rfl | step) | ⟨cpus,words⟩
      · obtain ⟨ss,path,pairs⟩ := ih rel rest
        exact ⟨_,.next (.inl (.inl rfl)) path,.cons ⟨_,rel,h⟩ pairs⟩
      · obtain ⟨t,act,next⟩ := project_step rel step
        obtain ⟨ss,path,pairs⟩ := ih next rest
        exact ⟨_,.next (.inl (.inr act)) path,.cons ⟨_,rel,h⟩ pairs⟩
      · let t : Control.Machine := ⟨s.cpus,view gp b.mem⟩
        have next : Link gp ptr t b := ⟨rfl,by rw [cpus]; exact rel.cpus,rel.valid,rel.fit⟩
        obtain ⟨ss,path,pairs⟩ := ih next rest
        have move : SourceStep s t := .inr ⟨rfl,fun i => words _⟩
        exact ⟨_,.next move path,.cons ⟨_,rel,h⟩ pairs⟩

/-- Ready fixed-pointer images, any interleaving of native steps and foreign
writes to any physical cell: one source trace with the same updates viewed
through GP, and every native load decodes and runs with an empty FIFO. -/
theorem checked_trace {gp ptr s m xs bytes} (h : Ready gp ptr s m)
    (images : Homes.Images s bytes)
    (tr : Prefix.Trace EnvStep (compileMachine (transform (Homes.allocate (prepare gp ptr s m)))) xs) :
    (∃ ss, Prefix.Trace SourceStep s ss ∧ Prefix.Aligned (Observes gp ptr) ss xs) ∧
    ((∀ u ∈ s.cpus, u.buf = []) → ∀ x ∈ xs, ∀ j (hx : j < x.cpus.length)
      (_hs : j < s.cpus.length) rd ra, fetch x.cpus[j] = some (.ld rd ra) →
        x.cpus[j].buf = [] ∧ dec (((bytes j).map UInt8.toNat).drop
          (bpos x.cpus[j].image x.cpus[j].pc.toNat)) = some (.ld rd ra,blen (.ld rd ra))) := by
  have code : Homes.Images (prepare gp ptr s m) bytes := by
    intro j hj
    have hs : j < s.cpus.length := by simpa [prepare] using hj
    simpa only [prepare,List.getElem_map,cpu] using images j hs
  obtain ⟨_,path,aligned⟩ := homes_trace code.admitted (prepared_words h) tr
  have initial : Link gp ptr s (prepare gp ptr s m) := ⟨h.memory,rfl,h.checked,h.addresses⟩
  refine ⟨unbase initial path aligned,?_⟩
  intro empty x seen j hx hs rd ra ld
  have clear : ∀ u ∈ (prepare gp ptr s m).cpus, u.buf = [] := by
    intro u hu
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hu
    simp [cpu,liftQ,empty v hv]
  exact homes_load_bytes code (prepared_words h) clear tr seen j hx (by simpa [prepare] using hs) ld

end FormLang.Backend.X64.TsoCfg.Base.Env
