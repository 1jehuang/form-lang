import FormLang.Architecture.ServicePlatformYieldNative

namespace FormLang.Architecture.ServicePlatformYieldStep
open Backend.X64 BootCallSite

private def walk : Nat → Int → XSt → Option (Int × XSt)
  | 0, pc, s => some (pc, s)
  | n+1, pc, s => do
    let i ← fetchX Dispatch.program pc
    let p ← next i pc s
    walk n p (exec1 i s)

/-- Execute the dispatch from the pre-CALL state through TEST. -/
def runTo (n pc : Nat) (x : XSt) : Option XSt := do
  let (p, z) ← walk n 0 (issue service x)
  guard (p = 24)
  let .ret ← fetchX Dispatch.program p | none
  guard (z.m.mem (z.r RSP) = 0x100326)
  guard (nextPC service z = pc)
  return reload service z

def run (x : XSt) : Option XSt := runTo 22 0x100337 x

private theorem walk_steps {p q x z n} (h : XSteps Dispatch.program p x q z n) :
    walk n p x = some (q, z) := by
  induction h with
  | refl => rfl
  | step hf hn _ ih => simp only [walk, hf, hn, ih, bind, Option.bind]

theorem replayTo {x z : XSt} {n pc : Nat} (h : XSteps Dispatch.program 0 (issue service x) 24 z n)
    (ra : z.m.mem (z.r RSP) = 0x100326) (hp : nextPC service z = pc) :
    runTo n pc x = some (reload service z) := by
  simp [runTo, walk_steps h, ra, hp, guard]
  rfl

theorem replay {x z : XSt} (h : XSteps Dispatch.program 0 (issue service x) 24 z 22)
    (ra : z.m.mem (z.r RSP) = 0x100326) (pc : nextPC service z = 0x100337) :
    run x = some (reload service z) := by
  exact replayTo h ra pc

private theorem readback {z : XSt} {c : Site} (hit : Dispatch.Low.Hit z.m c.reload false) :
    (reload c z).m.mem c.reload = (reload c z).r 0 := by
  rw [BootRestore.reload_memory (c := c) (z := z) hit]
  let a := (exec1 .ret z).set 0 c.reload
  have eq : a.m.reg 0 = c.reload := rfl
  have tr := Dispatch.Low.translate (m := a.m) (a := c.reload) (w := false) hit
  change z.m.mem c.reload = (exec1 (.ld 0 0) a).r 0
  simp only [exec1,x86,X86.step,eq,tr]; rfl

theorem result_at (i : Bool) {x z : XSt} (r : BootCallSite.Ready x i true)
    (h : XSteps Dispatch.program 0 (issue service x) 24 z 22)
    (read : (reload service z).r 0 = BootPair.token (!i)) :
    (reload service z).m.mem 0x101130 = BootPair.token (!i) := by
  obtain ⟨_,en,sv,_,_,dest⟩ := BootCallSite.prepare r
  generalize issue service x = s at en sv dest h
  obtain ⟨v,path,stop,_,_,_,_,_,hits⟩ := Dispatch.Low.wrapped en _ sv
  obtain ⟨rfl,_⟩ := ret_det stop h path
  have hit : Dispatch.Low.Hit z.m service.reload false := hits _ _ dest
  exact (readback (z := z) (c := service) hit).trans read

theorem result {x z : XSt} (r : BootCallSite.Ready x false true)
    (h : XSteps Dispatch.program 0 (issue service x) 24 z 22)
    (read : (reload service z).r 0 = 0x113000) :
    (reload service z).m.mem 0x101130 = 0x113000 := by
  exact result_at false r h read

end FormLang.Architecture.ServicePlatformYieldStep
