import FormLang.Machine.PrefixSites
import FormLang.Machine.ReturnIface
import FormLang.Machine.DepthGraph
import FormLang.Machine.KernelOrder

namespace FormLang.Machine.Kernel
open Proc

/-- Artifact admission includes ABI uses as well as the text and data image.
There is no success path after a prefix-window, stack-price or call-result failure. -/
def admit (i : Inputs) (f : File) : Except String Image := do
  let k ← check i f
  if !ReturnIface.accept k then throw "capture of a void primitive result"
  if !PrefixSites.accept k then throw "invalid prefix argument or transfer into scan window"
  if !StackRank.accept k then throw "stack budget not certified"
  if !DepthGraph.accept k then throw "unexpected edge in recursive components"
  if !KernelOrder.accept i k then throw "incomplete source, label or procedure expansion"
  return k

structure Admitted (i : Inputs) (f : File) (k : Image) : Prop extends Certified i f k where
  returns : ReturnIface.accept k = true
  windows : PrefixSites.accept k = true
  stack : StackRank.accept k = true
  components : DepthGraph.accept k = true
  order : KernelOrder.accept i k = true

variable {i : Inputs} {f : File} {k : Image}

theorem admitted (h : admit i f = .ok k) : Admitted i f k := by
  unfold admit at h
  cases c : check i f with
  | error e => rw [c] at h; contradiction
  | ok v =>
    rw [c] at h
    cases a : ReturnIface.accept v <;> simp [Bind.bind,Except.bind,a,pure,Except.pure] at h
    cases b : PrefixSites.accept v <;> simp [b] at h
    cases g : StackRank.accept v <;> simp [g] at h
    cases cpt : DepthGraph.accept v <;> simp [cpt] at h
    cases d : KernelOrder.accept i v <;> simp [d] at h
    subst v
    exact ⟨certified c,a,b,g,cpt,d⟩

end FormLang.Machine.Kernel
