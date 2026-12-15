import FormLang.Architecture.ServicePlatformStep

namespace FormLang.Architecture.ServicePlatformWrapEnds
open Backend.X64 ServicePlatformInitPrefix ServicePlatformInitABI ServicePlatformStep

private theorem sub : Site 0x10040d .subSP 4 :=
  ⟨by decide, by decide, by decide, by decide, fun _ => rfl⟩
private theorem base : Site 0x100411 (.mov 7 0xc0040) 5 :=
  ⟨by decide, by decide, by decide, by decide, fun _ => rfl⟩
private theorem count : Site 0x100416 (.mov 6 14) 5 :=
  ⟨by decide, by decide, by decide, by decide, fun _ => rfl⟩
private theorem call : Site 0x10041b (.call 0x890) 5 :=
  ⟨by decide, by decide, by decide, by decide, fun _ => rfl⟩
private theorem add : Site 0x100506 .addSP 4 :=
  ⟨by decide, by decide, by decide, by decide, fun _ => rfl⟩
private theorem ret : Site 0x10050a .ret 1 :=
  ⟨by decide, by decide, by decide, by decide, fun _ => rfl⟩

theorem enter {ram x} (live : Intact ram x) (sp : x.r RSP = 0x10cf48) :
    Path ram 0x10040d x 0x100cb0 (ServicePlatformInitReset.enter x) 4 := by
  let a := (flags x false false).set RSP (x.r RSP - 8)
  let b := a.set 7 0xc0040
  let c := b.set 6 14
  have ha : Intact ram a := ⟨live.frame, live.wrapper, live.reads⟩
  have hb : Intact ram b := ⟨live.frame, live.wrapper, live.reads⟩
  have hc : Intact ram c := ⟨live.frame, live.wrapper, live.reads⟩
  have first : Path ram 0x10040d x 0x100411 a 1 := by
    apply sub.run live
    unfold a
    rw [wrap, sp]
    rfl
  exact ((first.trans (base.run (q := 0x100416) (y := b) ha rfl)).trans
    (count.run (q := 0x10041b) (y := c) hb rfl)).trans (call.run hc rfl)

theorem leave {ram x} (live : Intact ram x) (sp : x.r RSP = 0x10cf40)
    (e : ServicePlatformInitReturn.Ended ram x) :
    Path ram 0x100506 x 0x10011b (ServicePlatformInitReturn.out x) 2 := by
  have h : Intact ram (ServicePlatformInitReturn.exiting x) :=
    ⟨live.frame, live.wrapper, live.reads⟩
  have first : Path ram 0x100506 x 0x10050a (ServicePlatformInitReturn.exiting x) 1 := by
    apply add.run live
    rw [wrap, ServicePlatformInitReturn.exiting, sp]
    rfl
  exact first.trans (ret.run h (by rw [wrap, popPC, e.target]; rfl))

end FormLang.Architecture.ServicePlatformWrapEnds
