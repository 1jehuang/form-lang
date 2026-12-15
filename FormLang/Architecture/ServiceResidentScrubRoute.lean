import FormLang.Architecture.ServiceResidentScrubCore

namespace FormLang.Architecture.ServiceResidentWipe.Scrub

theorem routed (rd : Reader) (r : Regs) (zf df ie : Bool) :
    let c := (r 0 % 2^32 == 1)
    Path rd (start 0x1003da r zf df ie) (start (entry c) r c df ie) (if c then 3 else 2) := by
  intro c
  have branch (b : Bool) : Path rd (start 0x1003dd r b df ie)
      (start (entry b) r b df ie) (if b then 2 else 1) := by
    cases b
    · exact .step at_1003dd rfl (.refl _)
    · exact .step at_1003dd rfl (.step at_1003e3 rfl (.refl _))
  have count : (if c then 3 else 2) = (if c then 2 else 1) + 1 := by cases c <;> rfl
  rw [count]
  exact .step at_1003da rfl (branch c)

private theorem jump (rd : Reader) (r : Regs) (zf df ie : Bool) (pc d : Nat)
    (h : pc + 5 + d = 0x11e000) :
    act rd (.jmp d) 5 (start pc r zf df ie) = some (start 0x11e000 r zf df ie) := by
  rw [← h]
  rfl

theorem entered (rd : Reader) (r : Regs) (zf df ie c : Bool) :
    Path rd (start (entry c) r zf df ie) (core 0x11e028 (stage r (codeFor c)) scalar []) 8 := by
  have prefixPath : Path rd (start (entry c) r zf df ie)
      (start 0x11e000 (put r 3 (codeFor c)) zf df ie) 2 := by
    cases c
    · exact .step (u := start 0x10062e (put r 3 0x11) zf df ie) at_100629 rfl
        (.step at_10062e (jump _ _ _ _ _ _ _ rfl) (.refl _))
    · exact .step (u := start 0x100638 (put r 3 0x10) zf df ie) at_100633 rfl
        (.step at_100638 (jump _ _ _ _ _ _ _ rfl) (.refl _))
  have setup : Path rd (start 0x11e000 (put r 3 (codeFor c)) zf df ie)
      (core 0x11e004 (stage r (codeFor c)) [] []) 3 := by
    exact .step (u := start 0x11e001 (put r 3 (codeFor c)) zf df false) at_11e000 rfl
      (.step (u := start 0x11e002 (put r 3 (codeFor c)) zf false false) at_11e001 rfl
      (.step at_11e002 rfl (.refl _)))
  refine (prefixPath.trans setup).trans (k := 3) ?_
  exact .step (u := core 0x11e010 (stage r (codeFor c)) [0x101128] []) at_11e004 rfl
    (.step (u := core 0x11e01c (stage r (codeFor c)) [0x101130,0x101128] []) at_11e010 rfl
    (.step at_11e01c rfl (.refl _)))

#print axioms routed
#print axioms entered
end FormLang.Architecture.ServiceResidentWipe.Scrub
