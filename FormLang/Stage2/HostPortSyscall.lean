import FormLang.Stage2.HostPortSteps
import FormLang.Stage2.HostedFilePort

/-!
# Command 4 at an actual caller occurrence

`LinuxPort` uses a cached, word-addressed X86 machine. `LinuxExec` uses
translated bytes, with no TLB in the state. Project the latter's entire
command page by *value* into any admissible former cache, rather than
identifying physical addresses in two different models. The two TLB hits
are explicit: a byte-level window by itself cannot imply a cached hit.

For slot 20, use the raw post-syscall memory and RAX from `HostedFile.Reply`.
The store to 9987 is executed, not supplied in that memory. The remaining
caller instructions (including RET) are part of `HostPort.Steps`. Nothing
here establishes that Linux returns the specified raw reply.
-/
namespace FormLang.Stage2.HostPort
open Artifact (Bytes)
open LinuxExec (State)
open Backend.X64 (XSt RSP)
open LinuxPort (Hit word)

namespace Syscall

/-- RAM[9980..9999] falls in the nineteenth zero-based 4 KiB page. -/
def Page (i : Nat) : Prop := 9728 ≤ i ∧ i < 10240

private def registers (x : State) : Nat → Nat
  | 0 => (x.reg .rax).toNat | 1 => (x.reg .rcx).toNat
  | 2 => (x.reg .rdx).toNat | 3 => (x.reg .rbx).toNat
  | 4 => (x.reg .rsp).toNat | 5 => (x.reg .rbp).toNat
  | 6 => (x.reg .rsi).toNat | 7 => (x.reg .rdi).toNat
  | 8 => (x.reg .r8).toNat | 9 => (x.reg .r9).toNat
  | 10 => (x.reg .r10).toNat | 11 => (x.reg .r11).toNat
  | 12 => (x.reg .r12).toNat | 13 => (x.reg .r13).toNat
  | 14 => (x.reg .r14).toNat | 15 => (x.reg .r15).toNat
  | _ => 0

private def page (f : Nat) (m : X86.MSt) (data : Nat → Nat) : Nat → Nat := fun p =>
  if f ≤ p ∧ p < f+4096 then data (9728 + (p-f)/8) else m.mem p

def entry (w : Window) (x : State) (f : Nat) (m : X86.MSt) : XSt :=
  ⟨{m with reg := registers x, mem := page f m (view w x).mem},x.cf,x.zf,x.df⟩

def reply (s : HostedFile.St) (r : HostedFile.Reply) (g : Nat) (os : XSt) : XSt :=
  let raw := HostedFile.kernel (Isa.upd s.mem 9999 4) r
  {os with m := {os.m with reg := X86.upd os.m.reg 0 r.rc, mem := page g os.m raw}}

/-- Exactly the words and live registers shared by the two projections. -/
structure Agrees (w : Window) (y : State) (g : Nat) (z : XSt) : Prop where
  ram : ∀ i, Page i → word g z i = (view w y).mem i
  sp : z.r RSP = (y.reg .rsp).toNat
  bp : z.r 5 = (y.reg .rbp).toNat
  limit : z.r 14 = (y.reg .r14).toNat
  base : z.r 15 = (y.reg .r15).toNat

variable {i : Nat} {f : Nat}

private theorem read_page (hi : Page i) (m : X86.MSt) (data : Nat → Nat) :
    page f m data (LinuxPort.slot f i) = data i := by
  unfold Page at hi
  unfold page LinuxPort.slot LinuxPort.addr
  rw [ite_eq_left (by omega)]
  congr 1; omega

theorem entry_word (w : Window) (x : State) (f : Nat) (m : X86.MSt) (hi : Page i) :
    word f (entry w x f m) i = (view w x).mem i := read_page hi _ _

theorem reply_word (s : HostedFile.St) (r : HostedFile.Reply) (g : Nat) (os : XSt) (hi : Page i) :
    word g (reply s r g os) i = HostedFile.kernel (Isa.upd s.mem 9999 4) r i := read_page hi _ _

end Syscall
open Syscall (entry reply Agrees Page)

variable {bs : Bytes} {w : Window} {service : Service} {history pre es : List Event}
  {ip exit f g : Nat} {caller x y post : State} {ev : Event} {m : X86.MSt} {os : XSt}
  {s : HostedFile.St} {r : HostedFile.Reply}

theorem Request.projected (req : Request bs w ev ip x) (f : Nat) (m : X86.MSt) :
    LinuxPort.request f (entry w x f m) = HostedFile.call ev.before := by
  have words (i : Nat) (hi : Page i) : word f (entry w x f m) i = ev.before i :=
    (Syscall.entry_word _ _ _ _ hi).trans (req.ram _ (by unfold Page LinuxSeed.hostWords at *; omega))
  simp only [LinuxPort.request,HostedFile.call]
  congr 1 <;> apply words <;> unfold Page <;> decide

/-- All seven registers loaded at SYSCALL in the cached machine, with
initializer values measured at the actual CALL target. -/
theorem Request.handoff (req : Request bs w ev ip x) (cmd : ev.command = 4) (hit : Hit f false m) :
    ∃ u, LinuxPort.Steps 0x180 (entry w x f m) 0x2e9 u [] 14 ∧
      LinuxPort.fetch 0x2e9 = some (.syscall,2) ∧ LinuxPort.args u = HostedFile.call ev.before ∧
      u.r RSP = w.sp-8 ∧ u.r 5 = w.sp+8+96 ∧ u.r 14 = LinuxSeed.hostWords ∧
      u.r 15 = LinuxSeed.hostBase := by
  obtain ⟨u,steps,sys,regs,_,_,sp,bp,lim,base⟩ :=
    LinuxPort.handoff (x := entry w x f m) (f := f) (req.rdx.trans cmd) hit
  exact ⟨u,steps,sys,regs.trans (req.projected f m),sp.trans req.sp,bp.trans req.bp,
    lim.trans req.limit,base.trans req.base⟩

theorem Landing.command4 (land : Landing bs ev exit) (cmd : ev.command = 4) : exit = 0x2ef := by
  cases land with
  | invoke _ e => have valid : 7 ≤ ev.command := e.valid.1; omega
  | _ => omega

/-- A full command-4 body paired with the slot-20 action. Both projected
machines agree at the same C3. In particular `r.rc` can encode an errno. -/
theorem Action.file_call (act : Action bs w service history (HostedFile.sys s r) ip caller x exit y post)
    (ok : LinuxSeed.verify bs = true) (before : Hit f false m) (back : Hit g true os.m) :
    LinuxSeed.portImage bs = LinuxPort.image ∧ exit = 0x2ef ∧ LinuxExec.fetch bs exit = some .ret ∧
    ∃ z, LinuxPort.Steps 0x180 (entry w x f m) exit z [(HostedFile.call s.mem,reply s r g os)] 16 ∧
      word g z 9987 = r.rc ∧ Agrees w y g z := by
  obtain ⟨_,_,file⟩ := LinuxSeed.verify_iff.mp ok
  have target := act.landing.command4 rfl
  refine ⟨(LinuxSeed.sections file).port.trans LinuxPort.image_decodes.symm,target,
    (act.landing.block ok).head,?_⟩
  obtain ⟨z,steps,_,result,frame,sp,bp,lim,base⟩ := LinuxPort.execute (x := entry w x f m)
    (reply := reply s r g os) (f := f) (g := g) act.request.rdx before back
  rw [act.request.projected] at steps
  rw [target]
  refine ⟨z,steps,result,?_,?_,?_,?_,?_⟩
  · intro i hi
    change word g z i = w.word y.mem _
    rw [act.effect.ram i (by unfold Page LinuxSeed.hostWords at *; omega)]
    by_cases eq : i = 9987
    · subst i; exact result
    have ne : LinuxPort.slot g i ≠ LinuxPort.slot g 9987 := by
      unfold Page LinuxPort.slot LinuxPort.addr at *; omega
    rw [word,frame _ ne]
    exact (Syscall.reply_word s r g os hi).trans (ite_eq_right eq).symm
  · rw [act.effect.sp]; exact sp
  · rw [act.effect.keep .rbp (.inl rfl)]; exact bp
  · rw [act.effect.keep .r14 (by simp [Live])]; exact lim
  · rw [act.effect.keep .r15 (by simp [Live])]; exact base

/-- Split the host trace at the specified occurrence, not at the first
matching syscall number. The suffix starts *after* the service RET and
all four NOPs, with exactly the previous requests plus this one. -/
theorem Steps.file_call {pc dst : Nat} {start last : State}
    (run : Steps bs w service [] pc start dst last (pre ++ HostedFile.sys s r :: es))
    (ok : LinuxSeed.verify bs = true) (before : Hit f false m) (back : Hit g true os.m) :
    ∃ ip caller u v post z,
      Steps bs w service [] pc start (ip+31) caller pre ∧
      Action bs w service pre (HostedFile.sys s r) ip caller u 0x2ef v post ∧
      LinuxPort.Steps 0x180 (entry w u f m) 0x2ef z [(HostedFile.call s.mem,reply s r g os)] 16 ∧
      word g z 9987 = r.rc ∧ Agrees w v g z ∧
      Steps bs w service (pre ++ [HostedFile.sys s r]) (ip+40) post dst last es := by
  obtain ⟨ip,caller,u,exit,v,post,head,act,tail⟩ := run.at_event
  obtain ⟨_,target,_,z,body,result,agree⟩ := act.file_call ok before back
  subst exit
  exact ⟨ip,caller,u,v,post,z,head,act,body,result,agree,tail⟩

end FormLang.Stage2.HostPort
