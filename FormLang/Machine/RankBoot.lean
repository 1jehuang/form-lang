import FormLang.Machine.LocalRank
import FormLang.Machine.RecordKeep

namespace FormLang.Machine.RankBoot
open Proc GateOrigins Spine DepthData DepthGraph StackBound Supervisor LocalRank
open Session EndToEnd

theorem start {i f k} (h : Kernel.Admitted i f k) (w : World) : Held k (spec f k w 0) := by
  rintro x hx
  cases hx
  obtain ⟨s, ms, _, pc, n, ent⟩ := h.roots.1
  refine LocalRank.here h (r := .site s) ms pc.symm ?_
  simp only [Needs, ent, StackBound.Pending, SessionReset.initial, BootRAM.returnPC]
  exact RecordChain.root h (by decide)

theorem trap {i f k} (h : Kernel.Admitted i f k) (r : Request) (m : RAM) (b : Ports.Bank) :
    Held k (Session.resume k r m b) := by
  rintro x hx
  cases hx
  obtain ⟨s, ms, _, pc, n, ent⟩ := h.roots.2
  refine LocalRank.here h (r := .site s) ms pc.symm ?_
  simp only [Needs, ent, StackBound.Pending, SessionTrap.initial, read_write_q]
  exact RecordChain.root h (by decide)

end FormLang.Machine.RankBoot
