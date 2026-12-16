import FormLang.Architecture.ServiceResidentNonceRun
import FormLang.Architecture.ServiceResidentNonceText
import FormLang.Architecture.ServiceResidentRawIndex

/-! An invariant of the linked RX loop, not a guard added to the runner.
After IN but before MOV, the byte is in AL and is not yet in RAM. -/
namespace FormLang.Architecture.ServiceResidentWitnessElf.Nonce
open Backend.X64 ServiceResidentPacked ServiceResident.Raw
open ServicePilotWirePoll (Status)

def committed (s : S) := if s.pc = 0x11e24f then s.rx-1 else s.rx

inductive PollSite (s : S) : Prop where
  | limit : s.pc = 0x11e222 → PollSite s
  | jump : s.pc = 0x11e227 → PollSite s
  | ready : s.pc = 0x11e230 → PollSite s
  | hit : s.pc = 0x11e232 → PollSite s
  | dec : s.pc = 0x11e234 → PollSite s
  | empty : s.pc = 0x11e237 → PollSite s
  | port : s.pc = 0x11e239 → PollSite s
  | input : s.pc = 0x11e23e → s.dx = 0x3fd → PollSite s
  | test : s.pc = 0x11e23f → PollSite s
  | clean : s.pc = 0x11e241 → PollSite s
  | error : s.pc = 0x11e243 → PollSite s

inductive DataSite (d : Status) (s : S) : Prop where
  | bump : s.pc = 0x11e245 → s.rx < 8 → s.di = 0x11b408+s.rx → DataSite d s
  | port : s.pc = 0x11e249 → s.rx < 8 → s.di = 0x11b408+s.rx+1 → DataSite d s
  | input : s.pc = 0x11e24e → s.rx < 8 → s.di = 0x11b408+s.rx+1 → s.dx = 0x3f8 → DataSite d s
  | store : s.pc = 0x11e24f → 0 < s.rx → s.di = 0x11b408+s.rx →
      s.ax.toUInt8 = d (s.rx-1) → DataSite d s

inductive EndSite (s : S) : Prop where
  | compare : s.pc = 0x11e252 → s.di = 0x11b408+s.rx → EndSite s
  | again : s.pc = 0x11e259 → s.di = 0x11b408+s.rx → s.zf = (s.rx == 8) → EndSite s
  | inspect : s.pc = 0x11e25b → s.rx = 8 → EndSite s
  | reject : s.pc = 0x11e263 → s.rx = 8 → EndSite s
  | zero : s.pc = 0x11e203 → EndSite s
  | ret : s.pc = 0x11e205 → s.ax = 0 → EndSite s
  | failed : s.pc = 0x1003da → s.sp = 0x11b020 → s.ax = 0 → EndSite s
  | done : s.pc = 0x11e265 → s.rx = 8 → EndSite s

inductive Site (d : Status) (s : S) : Prop where
  | address : s.pc = 0x11e21d → s.rx = 0 → Site d s
  | poll : PollSite s → s.rx < 8 → s.di = 0x11b408+s.rx → Site d s
  | data : DataSite d s → Site d s
  | last : EndSite s → Site d s

structure Tracked (x : XSt) (d : Status) (s : S) : Prop where
  bound : s.rx ≤ 8
  memory : s.base = write x 0x11b408 (window d 0 (committed s))
  stack : s.pc ≠ 0x1003da → s.sp = 0x11b018
  site : Site d s

variable {x : XSt} {d st : Status} {s t : S}

theorem Tracked.text (p : Tracked x d s) (h : Text x.m.mem) : Text s.base.m.mem := by
  rw [p.memory]
  apply h.written
  rw [window_length]
  unfold committed
  have := p.bound
  split <;> omega

/-- Invert the actual fetch without reducing the decoder against a symbolic memory. -/
theorem taken {pc w : Nat} {op : Op} (r : step st d s = some t) (atpc : s.pc = pc)
    (get : fetch s.base.m.mem pc = some (op,w)) : t = act st d op w s := by
  unfold step at r
  rw [atpc] at r
  split at r
  · contradiction
  rw [get] at r
  change (if port s op then some (act st d op w s) else none) = some t at r
  split at r
  · exact (Option.some.inj r).symm
  · contradiction

/-- Ordinary non-data instructions preserve the already committed prefix. -/
theorem Tracked.same (p : Tracked x d s) (sp : t.sp = s.sp) (active : s.pc ≠ 0x1003da)
    (old : s.pc ≠ 0x11e24f) (new : t.pc ≠ 0x11e24f) (base : t.base = s.base)
    (rx : t.rx = s.rx) (site : Site d t) : Tracked x d t := by
  refine ⟨rx ▸ p.bound, ?_, fun _ => sp.trans (p.stack active), site⟩
  rw [base, p.memory, committed, committed, ite_eq_right old, ite_eq_right new, rx]

#print axioms Tracked.text
#print axioms taken
#print axioms Tracked.same
end FormLang.Architecture.ServiceResidentWitnessElf.Nonce
