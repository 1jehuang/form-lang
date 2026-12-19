import FormLang.Machine.RowSite
import FormLang.Machine.KernelLink

namespace FormLang.Machine.KernelOrder
open Proc

def accept (i : Inputs) (k : Kernel.Image) : Bool :=
  match i.sources.mapM (fun x => readModule x.2 (x.1 == "Entry")) with
  | .error _ => false
  | .ok ms => RowOrigin.accept (ms.flatMap Module.functions) k.raw.entries
      k.program.layout k.program.rows

variable {i : Inputs} {f : File} {k : Kernel.Image}

theorem sound (h : Kernel.Certified i f k) (ok : accept i k = true) :
    ∃ ms, i.sources.mapM (fun x => readModule x.2 (x.1 == "Entry")) = .ok ms ∧
      RowOrigin.Aligned (ms.flatMap Module.functions) k.raw.entries k.program.layout k.program.rows ∧
      i.ordinary = (ms.flatMap Module.functions).map (fun d => (d.name,d.arity)) ∧
      Proc.pack f ms = .ok k.program.layout.globals ∧
      i.uniqueNames = true ∧ i.trusted = k.raw.entries.map (fun (n,a,_) => (n,a)) ∧
      Relocate.List.Forall₂ (Linked k.program.layout) k.program.rows k.sites := by
  obtain ⟨u,t,ms,p,o,g⟩ := SourceOrder.prepareLink_ok h.sources
  unfold accept at ok
  rw [p] at ok
  exact ⟨ms,p,RowOrigin.sound ok,o,g,u,t,Relocate.blocks_ok h.relocate⟩

variable {ds : List Definition}

theorem length (h : Kernel.Certified i f k)
    (a : RowOrigin.Aligned ds k.raw.entries k.program.layout k.program.rows) :
    k.sites.length = (ds.flatMap RowOrigin.rows).length :=
  (RowSite.ordered a h.relocate).length

theorem rowAt (h : Kernel.Certified i f k)
    (a : RowOrigin.Aligned ds k.raw.entries k.program.layout k.program.rows)
    {n : Nat} {s : Site} (e : k.sites[n]? = some s) :
    ∃ b, k.program.rows[n]? = some b ∧ Linked k.program.layout b s ∧
      (ds.flatMap RowOrigin.rows)[n]? = some (s.owner,b.line) := by
  exact (RowSite.ordered a h.relocate).rowAt e

end FormLang.Machine.KernelOrder
