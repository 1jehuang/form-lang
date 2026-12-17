import FormLang.Stage2.HostPortPackCached
import FormLang.Stage2.HostPortPackReplay

/-!
# Returning file transfers at the caller's physical CALL target

`HostedFile.Allowed` supplies the slot values, positive count, arena
bounds, separation and width or narrowing check. The cached proof selects
the loop and identifies its exact word patch. Replaying its fetched steps
on the original caller yields the *same* checked RET site, the transferred
RAM, and the physical frame. Neither a successful machine execution nor
any post-transfer bytes are assumed. No kernel edge occurs in this body.
-/
namespace FormLang.Stage2.HostPort
open Artifact (Bytes)
open Backend.X64 (XSt gnum)
open Hardware.SysVLeaf (Gpr)
open LinuxExec (State)

variable {bs : Bytes} {w : Window} {ev : Event} {ip : Nat} {x y : State}

private theorem Pack.effect {a b : XSt} (req : Request bs w ev ip x)
    (start : Pack.Sync w a x) (finish : Pack.Sync w b y) (stable : LinuxPack.Stable a b)
    (post : ∀ i, i < LinuxSeed.hostWords → b.m.mem (Pack.identity.phys (LinuxPort.addr i)) = ev.after i)
    (frame : ∀ p, OffRAM w p → y.mem p = x.mem p) : Effect w x ev y := by
  have kept (r : Gpr) (live : Live r ∨ r = .rsp) : y.reg r = x.reg r := by
    apply UInt64.toNat_inj.mp
    rw [← finish.reg,← start.reg]
    have range : (4 ≤ gnum r ∧ gnum r ≤ 5) ∨ 12 ≤ gnum r := by
      rcases live with (rfl | rfl | rfl | rfl | rfl) | rfl <;> decide
    apply stable.regs <;> omega
  exact ⟨fun i hi => (finish.ram i hi).symm.trans (post i hi),fun r hr => kept r (.inl hr),
    kept .rsp (.inr rfl),finish.df.symm.trans (stable.df.trans (start.df.trans req.df)),
    fun p off _ => frame p off⟩

/-- Commands 5 and 6 execute on the translated RAM of the request.
The endpoint includes the real RET and all four caller NOPs. -/
theorem Request.pack (req : Request bs w ev ip x) (ok : LinuxSeed.verify bs = true) (stack : Stack w)
    (allowed : HostedFile.Allowed ev) (cmd : ev.command = 5 ∨ ev.command = 6) :
    ∃ exit y, Pack.Run bs w ev ip x exit y := by
  have start := Pack.initial w x
  obtain ⟨exit,b,model,stable,land,post⟩ := Pack.cached ok allowed cmd start.iso req.df
    req.rdx req.limit req.base req.ram req.ram.bounded
  obtain ⟨y,body,finish,frame⟩ := start.run ok model
  exact ⟨exit,y,req,body,CheckedIO.endpoint req ok stack land
    (Pack.effect req start finish stable post frame)⟩

end FormLang.Stage2.HostPort
