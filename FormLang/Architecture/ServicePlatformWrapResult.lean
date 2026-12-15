import FormLang.Architecture.ServicePlatformStep

/-! The two-instruction return-value checks stop before either successor runs. -/
namespace FormLang.Architecture.ServicePlatformWrapResult
open Backend.X64 BootByteWalk ServicePlatformInitABI ServicePlatformInitCode
open ServicePlatformInitPrefix ServicePlatformStep

variable {ram : Bytes} {x : XSt} {pc : Nat}

private structure Check (pc : Nat) : Prop where
  cmp : Site pc (.cmp 1) 4
  jne : Site (pc + 4) (.jne (0x101050 - (pc + 10))) 6

private theorem run (site : Check pc) (live : Intact ram x) :
    Path ram pc x (if x.r 0 = 1 then pc + 10 else 0x101050)
      (flags x (decide (x.r 0 < 1)) (decide (x.r 0 = 1))) 2 := by
  let y := flags x (decide (x.r 0 < 1)) (decide (x.r 0 = 1))
  have next : Intact ram y := ⟨live.frame, live.wrapper, live.reads⟩
  have bound : pc + 10 ≤ 0x101050 := by have := site.jne.high; omega
  refine Steps.trans (site.cmp.run (q := pc + 4) (y := y) live rfl) (site.jne.run next ?_)
  by_cases ok : x.r 0 = 1 <;> simp [wrap, y, flags, ok, Nat.add_assoc]
  omega

private theorem checkAt
    (low : 0x10040d ≤ pc) (high : pc + 10 ≤ 0x10050b)
    (cmp : (caller.data.toList.drop (pc - 0x10040d)).take 4 = [0x48, 0x83, 0xf8, 1])
    (a b : UInt8)
    (jne : (caller.data.toList.drop (pc + 4 - 0x10040d)).take 6 = [0x0f, 0x85, a, b, 0, 0])
    (decode : ∀ tail, ServicePlatformWrapDecode.decode ([0x0f, 0x85, a, b, 0, 0] ++ tail) =
      some (.jne (0x101050 - (pc + 10)), 6)) : Check pc := by
  constructor
  · refine ⟨low, by decide, by decide, by omega, ?_⟩
    rw [cmp]; intro; rfl
  · refine ⟨by omega, by decide, by decide, high, ?_⟩
    rw [jne]; exact decode

private theorem reserveSite (i : Bool) : Check (reservePC i) := by
  cases i
  · exact checkAt (by decide) (by decide) (by decide +kernel) 0xdb 0xb (by decide +kernel) (fun _ => rfl)
  · exact checkAt (by decide) (by decide) (by decide +kernel) 0x68 0xb (by decide +kernel) (fun _ => rfl)

private theorem dispatchSite (i : Bool) : Check (dispatchPC i) := by
  cases i
  · exact checkAt (by decide) (by decide) (by decide +kernel) 0xbd 0xb (by decide +kernel) (fun _ => rfl)
  · exact checkAt (by decide) (by decide) (by decide +kernel) 0x4a 0xb (by decide +kernel) (fun _ => rfl)

theorem reserve (live : Intact ram x) (ok : x.r 0 = 1) (i : Bool) :
    Path ram (reservePC i) x (reservePC i + 10) (tested x) 2 := by
  simpa [ok, tested] using run (reserveSite i) live

theorem reserve_bad (live : Intact ram x) (ne : x.r 0 ≠ 1) (i : Bool) :
    Path ram (reservePC i) x 0x101050
      (flags x (decide (x.r 0 < 1)) (decide (x.r 0 = 1))) 2 := by
  simpa only [ite_eq_right ne] using run (reserveSite i) live

theorem dispatch (live : Intact ram x) (ok : x.r 0 = 1) (i : Bool) :
    Path ram (dispatchPC i) x (dispatchPC i + 10) (tested x) 2 := by
  simpa [ok, tested] using run (dispatchSite i) live

theorem dispatch_bad (live : Intact ram x) (ne : x.r 0 ≠ 1) (i : Bool) :
    Path ram (dispatchPC i) x 0x101050
      (flags x (decide (x.r 0 < 1)) (decide (x.r 0 = 1))) 2 := by
  simpa only [ite_eq_right ne] using run (dispatchSite i) live

end FormLang.Architecture.ServicePlatformWrapResult
