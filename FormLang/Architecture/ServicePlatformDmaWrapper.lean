import FormLang.Architecture.ServicePlatformDmaStep
import FormLang.Architecture.ServicePlatformStepLaunch

/-! Exterior frame of the startup wrapper. `InitABI.Frame` alone does not
cover high memory. Reuse each certified subpath and check its strict interior
against the pinned sites, including the two high absolute stores. Derive the
last step from its actual endpoint, not from an assumed stack address. -/
namespace FormLang.Architecture.ServicePlatformDma
open Backend.X64 BootByteWalk ServicePlatformInitABI ServicePlatformInitCode
open ServicePlatformStep ServicePlatformInitPrefix
open ServicePlatform (reserved)
open Sys.KBootQuota (data saved)

variable {initial ram : Bytes} {pc q k : Nat} {x y : XSt} {i : Bool} {m : Sys.KAdmission.Mem}

theorem framed_step (op : step pc x = some (q,y)) (fr : Framed x y) :
    ∀ {r z}, step pc x = some (r,z) → Framed x z := by
  intro r z e
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (e.symm.trans op))
  exact fr

namespace Wrapper

private def Interior (pc : Nat) (x : XSt) (k : Nat) : Prop :=
  ∀ ⦃ram q y⦄, Path ram pc x q y (k+1) → Framed x y → Local pc x q y (k+1)

private theorem single (p : Path ram pc x q y 1) : step pc x = some (q,y) := by
  cases p with
  | cons _ op tail => cases tail; exact op

private theorem last : Interior pc x 0 := by
  intro _ _ _ p fr
  exact Steps.one (framed_step (single p) fr) (single p)

private theorem before {o n} (s : Site pc o n) (op : wrap (pc+n) x o = some (q,y))
    (fr : Framed x y) (next : Interior q y k) : Interior pc x (k+1) := by
  intro ram r z p total
  cases p with
  | cons a h tail =>
    have e := single (s.run a.intact op)
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (e.symm.trans h))
    exact .cons (framed_step h fr) h (next tail fun j hj => (total j hj).trans (fr j hj).symm)

private theorem pushed {u : XSt} (hit : Dispatch.Low.Hit u.m (u.r RSP - 8) true)
    (protectedSlot : reserved (u.r RSP - 8)) (addr : Nat) : Framed u (BootCallSite.call u addr) := by
  intro a ha
  rw [(BootCallSite.call_step u addr hit).2.2.2.1]
  exact ite_eq_right (show a ≠ u.r RSP - 8 from fun e => ha (e ▸ protectedSlot))

private theorem fixed {o n} (bs : List UInt8)
    (bounds : 0x10040d ≤ pc ∧ 0 < n ∧ n ≤ 15 ∧ pc+n ≤ 0x10050b)
    (bytes : (caller.data.toList.drop (pc - 0x10040d)).take n = bs)
    (decode : ∀ tail, ServicePlatformWrapDecode.decode (bs ++ tail) = some (o,n)) :
    Site pc o n :=
  ⟨bounds.1,bounds.2.1,bounds.2.2.1,bounds.2.2.2,by rw [bytes]; exact decode⟩

theorem enter (live : Intact ram x) (sp : x.r RSP = 0x10cf48)
    (stack : ∀ a, 0x10c000 ≤ a → a < 0x10d000 → ∀ w, Dispatch.Low.Hit x.m a w) :
    Local 0x10040d x 0x100cb0 (ServicePlatformInitReset.enter x) 4 := by
  have sites : Interior 0x10040d x 3 := by
    refine before (o := .subSP) (n := 4) ?_ rfl (fun _ _ => rfl) ?_
    · exact fixed [0x48,0x83,0xec,8] (by decide) (by decide +kernel) (fun _ => rfl)
    refine before (o := .mov 7 0xc0040) (n := 5) ?_ rfl (fun _ _ => rfl) ?_
    · exact fixed [0xbf,0x40,0,0xc,0] (by decide) (by decide +kernel) (fun _ => rfl)
    refine before (o := .mov 6 14) (n := 5) ?_ rfl (fun _ _ => rfl) last
    exact fixed [0xbe,14,0,0,0] (by decide) (by decide +kernel) (fun _ => rfl)
  let u := (((flags x false false).set RSP (x.r RSP - 8)).set 7 0xc0040).set 6 14
  have slot : u.r RSP - 8 = 0x10cf38 := by change x.r RSP - 8 - 8 = _; rw [sp]
  apply sites (ServicePlatformWrapEnds.enter live sp)
  exact pushed (u := u) (by rw [slot]; exact stack _ (by decide) (by decide) true)
    (by rw [slot]; unfold reserved; decide) 0x100420

theorem leave (p : Path ram 0x100506 x q y 2) (fr : Framed x y) : Local 0x100506 x q y 2 := by
  have sites : Interior 0x100506 x 1 := by
    refine before (o := .addSP) (n := 4) ?_ rfl (fun _ _ => rfl) last
    exact fixed [0x48,0x83,0xc4,8] (by decide) (by decide +kernel) (fun _ => rfl)
  exact sites p fr

private theorem args {p : Nat} (s : State x m)
    (clear : Site (p - 20) .clear 2)
    (load : Site (p - 20 + 2) (.load 6 (8*saved i)) 8)
    (mov : Site (p - 20 + 2 + 8) (.mov 2 0x400000) 5)
    (path : Path ram (p - 20) x q (issue x i p) 4) :
    Local (p - 20) x q (issue x i p) 4 := by
  have sites : Interior (p - 20) x 3 := by
    exact before clear rfl (fun _ _ => rfl) (before load rfl (fun _ _ => rfl)
      (before mov rfl (fun _ _ => rfl) last))
  let u := Quota.Low.reenter i (tested x)
  have slot : u.r RSP - 8 = 0x10cf38 := by change x.r RSP - 8 = _; rw [s.sp]
  apply sites path
  exact pushed (u := u) (by rw [slot]; exact s.stack _ (by decide) (by decide) true)
    (by rw [slot]; unfold reserved; decide) p

private theorem savedSite (pos : pc = reservePC i ∨ pc = dispatchPC i) :
    Site (pc - 20 + 2) (.load 6 (8*saved i)) 8 := by
  refine fixed [0x48,0x8b,0x34,0x25,(8*i.toNat).toUInt8,0x10,0x10,0] ?_ ?_ ?_
  all_goals rcases pos with rfl|rfl <;> cases i <;> first | exact fun _ => rfl | decide +kernel

theorem arguments (s : State x m) (i : Bool) (pos : pc = reservePC i ∨ pc = dispatchPC i)
    (path : Path ram (pc - 20) x q (issue x i pc) 4) :
    Local (pc - 20) x q (issue x i pc) 4 := by
  refine args s ?_ (savedSite pos) ?_ path
  · rcases pos with rfl|rfl <;> cases i <;>
      exact fixed [0x31,0xff] (by decide) (by decide +kernel) (fun _ => rfl)
  · rcases pos with rfl|rfl <;> cases i <;>
      exact fixed [0xba,0,0,0x40,0] (by decide) (by decide +kernel) (fun _ => rfl)

theorem result (i : Bool) (pos : pc = reservePC i ∨ pc = dispatchPC i)
    (path : Path ram pc x q (tested x) 2) : Local pc x q (tested x) 2 := by
  have cmp : Site pc (.cmp 1) 4 := by
    rcases pos with rfl|rfl <;> cases i <;>
      exact fixed [0x48,0x83,0xf8,1] (by decide) (by decide +kernel) (fun _ => rfl)
  have sites : Interior pc x 1 := before cmp rfl (fun _ _ => rfl) last
  exact sites path (fun _ _ => rfl)

private theorem guarded (i : Bool) (fuel : x.r 0 ≤ 256) : Interior (reservePC i - 43) x 3 := by
  have cmp : Site (reservePC i - 43) (.cmp 256) 6 := by
    cases i <;> exact fixed [0x48,0x3d,0,1,0,0] (by decide) (by decide +kernel) (fun _ => rfl)
  have jump : Site (reservePC i - 43 + 6) (.ja (0x101050 - (reservePC i - 31))) 6 := by
    cases i
    · exact fixed [15,135,4,12,0,0] (by decide) (by decide +kernel) (fun _ => rfl)
    · exact fixed [15,135,145,11,0,0] (by decide) (by decide +kernel) (fun _ => rfl)
  have inc : Site (reservePC i - 31) .inc 3 := by
    cases i <;> exact fixed [0x48,0xff,0xc0] (by decide) (by decide +kernel) (fun _ => rfl)
  let y := flags x (decide (x.r 0 < 256)) (decide (x.r 0 = 256))
  refine before cmp rfl (fun _ _ => rfl) (before (q := reservePC i - 31) (y := y) jump ?_
    (fun _ _ => rfl) (before inc rfl (fun _ _ => rfl) last))
  have pos : 43 ≤ reservePC i := by cases i <;> decide
  rcases Nat.lt_or_eq_of_le fuel with lt|eq <;> simp [wrap,y,flags, *] <;> omega

private theorem put_frame (x : XSt) (a v : Nat) (ok : reserved a) :
    Framed x (ServicePlatformStep.put x a v) := by
  intro j hj
  exact ite_eq_right (show j ≠ a from fun e => hj (e ▸ ok))

private theorem prep (i : Bool) (fuel : x.m.mem (8*(data i+2)) ≤ 256) :
    Interior (reservePC i - 75) x 6 := by
  let a := ServicePlatformStep.put x 0x4001e0 (64 + 4*i.toNat)
  let b := ServicePlatformStep.put a (0x600200 + 56*i.toNat) 257
  have cur : Site (reservePC i - 75) (.store 0x4001e0 (64 + 4*i.toNat)) 12 := by
    refine fixed [72,199,4,37,224,1,64,0,(64 + 4*i.toNat).toUInt8,0,0,0] ?_ ?_ ?_
    all_goals cases i <;> first | exact fun _ => rfl | decide +kernel
  have cap : Site (reservePC i - 75 + 12) (.store (0x600200 + 56*i.toNat) 257) 12 := by
    refine fixed [72,199,4,37,(56*i.toNat).toUInt8,2,96,0,1,1,0,0] ?_ ?_ ?_
    all_goals cases i <;> first | exact fun _ => rfl | decide +kernel
  have gas : Site (reservePC i - 75 + 12 + 12) (.load 0 (8*(data i+2))) 8 := by
    cases i
    · exact fixed [72,139,4,37,16,112,16,0] (by decide) (by decide +kernel) (fun _ => rfl)
    · exact fixed [72,139,4,37,16,16,17,0] (by decide) (by decide +kernel) (fun _ => rfl)
  refine before (x := x) (k := 5) cur rfl (put_frame _ _ _ (by unfold reserved; decide)) ?_
  refine before (x := a) (k := 4) cap rfl (put_frame _ _ _ (by cases i <;> unfold reserved <;> decide)) ?_
  refine before (x := b) (k := 3) gas rfl (fun _ _ => rfl) ?_
  rw [show reservePC i - 75 + 12 + 12 + 8 = reservePC i - 43 by cases i <;> decide]
  apply guarded
  change b.m.mem (8*(data i+2)) ≤ 256
  cases i <;> exact fuel

theorem prepare (fuel : x.m.mem (8*(data i+2)) ≤ 256)
    (path : Path ram (reservePC i - 75) x q (ServicePlatformInitABI.prepare x i) 7) :
    Local (reservePC i - 75) x q (ServicePlatformInitABI.prepare x i) 7 := by
  apply prep i fuel path
  intro a ha
  have bound : i.toNat ≤ 1 := by cases i <;> decide
  unfold reserved at ha
  simp only [ServicePlatformInitABI.prepare,flags,XSt.set,X86.upd,ite_eq_right
    (show a ≠ 0x101000 + 8*i.toNat by omega),ite_eq_right
    (show a ≠ 0x600200 + 56*i.toNat by omega),ite_eq_right (show a ≠ 0x4001e0 by omega)]

end Wrapper
end FormLang.Architecture.ServicePlatformDma
