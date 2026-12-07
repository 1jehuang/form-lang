import FormLang.Hardware.MemoryAccess

/-! Effective-domain projection, VT-d architecture spec rev 4.1 §2.5.1.
The caller supplies effective requester translations with stable mappings,
no bypass, no peer-to-peer traffic and no concurrent writes. Not a VT-d
page-table walker, PCIe transaction or claim about a configured device. -/
namespace FormLang.Hardware.Dma
open MemoryAccess

structure Controller where
  env : Nat → Env
  owns : Nat → Nat → Prop
  confined : ∀ d a p, check (env d) .write a = .ok p → owns d p

/-- A successful checked DMA write cannot alter any byte outside its assigned
physical domain, even if adjacent I/O virtual bytes map to nonadjacent RAM. -/
theorem isolated (c : Controller) (d a n value q : Nat) (mem after : Ram)
    (h : store (c.env d) mem a n value = .ok after) (outside : ¬ c.owns d q) :
    after q = mem q := by
  cases hp : resolve (c.env d) .write a n with
  | error err => simp [store, hp, Bind.bind, Except.bind] at h
  | ok ps =>
    have eq : encode mem value ps = after := by simpa [store, hp, Bind.bind, Except.bind, Pure.pure, Except.pure] using h
    rw [←eq]; apply encode_frame
    intro hm
    obtain ⟨i, hi, hq⟩ := List.mem_iff_getElem.mp hm
    have hc := ((resolve_ok_iff _ _ _ _ _).mp hp).2 i hi
    exact outside (hq ▸ c.confined d _ _ hc)

end FormLang.Hardware.Dma
