import FormLang.Stage2.RegisterGuestEmitOutput

/-! `row` invariant. The patched prefix and unresolved suffix partition the
same RAM buffer. Printing a row preserves both partitions, the inclusive
index, decimal powers and the heap fields needed by all later rows. -/
namespace FormLang.Stage2.RegisterGuest.Emit
open Isa SelfHost SelfHost.Stage1
open NamedControl (ptr)
open Wire (Row)

structure Snapshot (d : Dict) (tab : NamedControl.Table) (last k : Nat)
    (pre : List Instr) (rs : List Row) (s : St) : Prop where
  small : last < 16384
  size : k + rs.length = last
  length : pre.length = k
  pc : s.regs R.pc = ptr last
  index : Indexed s.mem last
  powers : Powers s.mem
  labels : Wire.Labels d tab rs s.mem
  code : At s.mem 10000 (assemble pre)
  raw : At s.mem (ptr k) (Wire.words d rs)

variable {s t : St} {ws text xs : List Nat} {i : Instr} {pre : List Instr}
  {d : Dict} {tab addr : NamedControl.Table} {last k : Nat} {r : Row} {rs : List Row}

namespace Snapshot

theorem frame (h : Snapshot d tab last k pre rs s) (pc : t.regs R.pc = s.regs R.pc)
    (same : ∀ a, a < 175536 ∨ 2000000 ≤ a → t.mem a = s.mem a) :
    Snapshot d tab last k pre rs t := by
  have := h.small
  have := h.size
  refine ⟨h.small,h.size,h.length,pc.trans h.pc,?_,?_,?_,?_,?_⟩
  · intro j hi
    exact (same _ (.inl (by unfold ptr; omega))).trans (h.index _ hi)
  · intro j hi
    exact (same _ (.inl (by omega))).trans (h.powers _ hi)
  · intro x mem
    obtain ⟨tag,value⟩ := h.labels x mem
    exact ⟨tag,(same _ (.inr (by omega))).trans value⟩
  · apply At_frame h.code
    intro a _ hi
    rw [assemble_length,h.length] at hi
    exact same a (.inl (by omega))
  · apply At_frame h.raw
    intro a _ hi
    rw [Wire.length_words,ptr] at hi
    exact same a (.inl (by omega))

theorem write (h : Snapshot d tab last k pre rs s) (live : Live ws text s) (out : Wrote s xs t) :
    Snapshot d tab last k pre rs t := h.frame out.pc fun a away => out.outside live a (by omega)

theorem head (h : Snapshot d tab last k pre (r :: rs) s) (p : s.regs R.p = ptr k) :
    At s.mem (s.regs R.p) (r.cells d) ∧
      (∀ x, r = .ref x → 2000000 ≤ d x ∧ s.mem (d x+4) = tab x) := by
  rw [p]
  have raw := h.raw
  rw [Wire.words,List.flatMap_cons,At_append] at raw
  exact ⟨raw.1,fun x eq => h.labels x (List.mem_cons.mpr (.inl eq.symm))⟩

theorem step (h : Snapshot d tab last k pre (r :: rs) s) (p : s.regs R.p = ptr k)
    (pat : Patched s t i) : Snapshot d tab last (k+1) (pre ++ [i]) rs t := by
  have size := h.size
  rw [List.length_cons] at size
  have low : 10000 ≤ s.regs R.p := by rw [p,ptr]; omega
  have high : s.regs R.p < 75536 := by rw [p,ptr]; have := h.small; omega
  have next : ptr (k+1) = s.regs R.p+4 := by rw [p]; unfold ptr; omega
  refine ⟨h.small,by omega,by rw [List.length_append,h.length]; rfl,pat.pc.trans h.pc,?_,?_,?_,?_,?_⟩
  · intro j hi
    rw [pat.same _ (by unfold ptr; omega) (by unfold ptr; omega)]
    exact h.index j hi
  · intro j hi
    exact (pat.same _ (by omega) (by omega)).trans (h.powers _ hi)
  · intro x mem
    obtain ⟨tag,value⟩ := h.labels x (.tail _ mem)
    exact ⟨tag,(pat.same _ (by omega) (by omega)).trans value⟩
  · have append : assemble (pre ++ [i]) = assemble pre ++ encode i := by
      rw [assemble,List.flatMap_append,List.flatMap_singleton]; rfl
    rw [append,At_append,assemble_length,h.length]
    refine ⟨At_frame h.code ?_,by rw [← ptr,← p]; exact pat.data⟩
    intro a _ hi
    rw [assemble_length,h.length] at hi
    rw [ptr] at p
    exact pat.same _ (by omega) (by omega)
  · have raw := h.raw
    rw [Wire.words,List.flatMap_cons,At_append,Row.length_cells,← p,← next] at raw
    apply At_frame raw.2
    intro a lo _
    exact pat.same _ (by omega) (by omega)

private theorem publish (h : Snapshot d tab last k pre [] s) (p : s.regs R.p = ptr k)
    (live : Live ws text s) : ∃ t, Run B.row s B.halt t ∧ Finished ws text pre t := by
  have eq : k = last := h.size
  have endp : s.regs R.p = s.regs R.pc := by rw [p,eq,h.pc]
  let t := store s 524287 (s.regs R.cursor - 1048576)
  have path : Run B.row s B.halt t := Run.yes (l := .publish) (decide_eq_true endp)
    (Run.store (Run.label Run.refl))
  have total : t.mem 524287 = (ws ++ text).length := by
    unfold t; rw [store_mem,ite_eq_left rfl,live.cursor]; omega
  have data : At t.mem 1048576 (ws ++ text) := At_upd_out live.bytes (.inl (by decide))
  have code : At t.mem 10000 (assemble pre) := by
    apply At_upd_out h.code
    rw [assemble_length,h.length,eq]; have := h.small; omega
  have out : Published ws text t := ⟨⟨live.split,live.cursor,live.start,data,live.room,live.fit⟩,total⟩
  rw [← h.length] at p
  exact ⟨t,path,out,p,endp.symm.trans p,code⟩

end Snapshot

/-- At a row boundary `text` is already present, not an extra source
parameter. Further text is exactly what the symbol pass can resolve. -/
theorem rows (h : Snapshot d tab last k pre rs s) (p : s.regs R.p = ptr k)
    (live : Live ws text s) (sound : Wire.Sound tab addr last k rs) :
    ∃ t, Run B.row s B.halt t ∧
      Result ws (text ++ (Wire.linked tab addr k rs).flatMap row)
        (pre ++ Wire.linked tab addr k rs) (Wire.Complete tab rs) t := by
  induction rs generalizing s k text pre with
  | nil =>
    obtain ⟨t,path,out⟩ := h.publish p live
    rw [Wire.linked,List.flatMap_nil,List.append_nil,List.append_nil]
    exact ⟨t,path,.success (by simp [Wire.Complete]) out⟩
  | cons r rs ih =>
    obtain ⟨data,label⟩ := h.head p
    have size := h.size
    rw [List.length_cons] at size
    have atRow : k < last := by omega
    rw [Wire.linked]
    split
    · rename_i hit
      obtain ⟨proper,words,tail⟩ := sound.cons
      obtain ⟨u,patchPath,pat⟩ := patch h.pc p atRow h.index data label proper hit
      have next := h.step p pat
      have low : s.regs R.p < 75536 := by rw [p,ptr]; have := h.small; omega
      have start := live.patch pat low
      have code := pat.data
      rw [← pat.p] at code
      have cur := start.bounds.1
      rw [List.flatMap_cons,← List.append_assoc]
      cases opcode code words next.powers (by omega) (by rw [pat.p]; omega) with
      | done t fit path out advance =>
        have pos : t.regs R.p = ptr (k+1) := by rw [advance,pat.p,p]; unfold ptr; omega
        obtain ⟨v,run,res⟩ := ih (next.write start out) pos (start.grow out fit) tail
        rw [List.append_assoc pre,List.singleton_append] at res
        rw [show Wire.Complete tab (r :: rs) = Wire.Complete tab rs by
          apply propext; rw [Wire.complete_cons,and_iff_right hit]]
        exact ⟨v,patchPath.trans (path.trans run),res⟩
      | full t over path out =>
        obtain ⟨long,partialOut⟩ := start.overflow out over ((Wire.linked tab addr (k+1) rs).flatMap row)
        exact ⟨t,patchPath.trans path,.failure (.inr long) partialOut⟩
    · rename_i miss
      have more : s.regs R.p ≠ s.regs R.pc := by rw [p,h.pc]; unfold ptr; omega
      obtain ⟨t,path,mem,cursor,limit⟩ := missing more data label miss
      rw [List.flatMap_nil,List.append_nil]
      refine ⟨t,path,.failure (.inl (fun all => miss (Wire.complete_cons.mp all).1)) ?_⟩
      rw [List.take_of_length_le live.fit]
      exact live.frame cursor limit fun a _ => congrFun mem a

end FormLang.Stage2.RegisterGuest.Emit
