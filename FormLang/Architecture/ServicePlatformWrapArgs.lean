import FormLang.Architecture.ServicePlatformStep

namespace FormLang.Architecture.ServicePlatformWrapArgs
open Backend.X64 ServicePlatformInitABI ServicePlatformInitCode ServicePlatformInitPrefix
open ServicePlatformStep

private theorem arguments {ram x i p d} (live : Intact ram x)
    (clear : Site p .clear 2)
    (load : Site (p+2) (.load 6 (8 * Sys.KBootQuota.saved i)) 8)
    (mov : Site (p+10) (.mov 2 0x400000) 5)
    (call : Site (p+15) (.call d) 5) :
    Path ram p x (p+20+d) (issue x i (p+20)) 4 := by
  let a := (tested x).set 7 0
  let b := a.set 6 (x.m.mem (8 * Sys.KBootQuota.saved i))
  have ha : Intact ram a := ⟨live.frame, live.wrapper, live.reads⟩
  have hb : Intact ram b := ⟨live.frame, live.wrapper, live.reads⟩
  have hc : Intact ram (b.set 2 0x400000) := ⟨live.frame, live.wrapper, live.reads⟩
  exact (clear.run live (q := p+2) (y := a) rfl).trans <|
    (load.run ha (q := p+10) (y := b) rfl).trans <|
    (mov.run hb (q := p+15) (y := b.set 2 0x400000) rfl).trans (call.run hc rfl)

private def encoding : ServicePlatformWrapDecode.Op → List UInt8
  | .clear => [0x31, 0xff]
  | .load _ a => [0x48, 0x8b, 0x34, 0x25, a.toUInt8, 0x10, 0x10, 0]
  | .mov _ _ => [0xba, 0, 0, 0x40, 0]
  | .call d => [0xe8, d.toUInt8, (d / 256).toUInt8, (d / 65536).toUInt8, 0]
  | _ => []

private theorem atBytes {pc o n}
    (low : 0x10040d ≤ pc) (pos : 0 < n) (width : n ≤ 15) (high : pc+n ≤ 0x10050b)
    (bytes : (caller.data.toList.drop (pc - 0x10040d)).take n = encoding o)
    (decode : ∀ tail, ServicePlatformWrapDecode.decode (encoding o ++ tail) = some (o,n)) :
    Site pc o n := by
  refine ⟨low, pos, width, high, ?_⟩
  rw [bytes]; exact decode

theorem reserve {ram x} (live : Intact ram x) (i : Bool) :
    Path ram (reservePC i - 20) x (0xff000 + Sys.KBootQuota.offset i .reserve)
      (issue x i (reservePC i)) 4 := by
  have h := arguments (i := i) (p := reservePC i - 20) (d := reserveTarget i - reservePC i) live
  cases i <;> refine h ?_ ?_ ?_ ?_
  all_goals
    exact atBytes (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (fun _ => rfl)

theorem dispatch {ram x} (live : Intact ram x) (i : Bool) :
    Path ram (dispatchPC i - 20) x (0xff000 + Sys.KBootQuota.offset i .dispatch)
      (issue x i (dispatchPC i)) 4 := by
  have h := arguments (i := i) (p := dispatchPC i - 20) (d := dispatchTarget i - dispatchPC i) live
  cases i <;> refine h ?_ ?_ ?_ ?_
  all_goals
    exact atBytes (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (fun _ => rfl)

end FormLang.Architecture.ServicePlatformWrapArgs
