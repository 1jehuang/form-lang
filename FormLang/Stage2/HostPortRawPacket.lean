import FormLang.Stage2.HostPortRawSetup

/-!
# The OS packet and the launcher's result store

The external contract is at SYSCALL, *before* MOV [RBX+56],RAX. The
kernel supplies RAX (including encoded errors), a clear DF, and ordinary
RAM with only the file operation's private result region replaced. The
same translation window must remain usable. This is not a proof about
Linux, descriptors, short transfers, or filesystem state.
-/
namespace FormLang.Stage2.HostPort.Raw
open Artifact (Bytes)
open Hardware MemoryAccess
open LinuxExec (State)
open LinuxSeed (hostWords verify)
open SimdGuest.Host (lower)
open HostedFile (Reply St Mem kernel sys)

/-- A physical realization of the observed raw file packet. `u` is the
input to 0F 05. No service exit, caller state, or success bit is supplied. -/
structure Packet (w : Window) (u : State) (r : Reply) (reply : State) : Prop where
  rc : (reply.reg .rax).toNat = r.rc
  df : reply.df = false
  ram : Mapped w reply.mem (kernel (view w u).mem r)
  frame : ∀ p, OffRAM w p → reply.mem p = u.mem p

variable {bs : Bytes} {w : Window} {u x reply : State} {r : Reply} {m : Mem} {s : St}

/-- Every bounded reply has a byte representation, even on failure. Use
the window's word-realization theorem only for the raw buffer image, and
keep the original physical bytes everywhere outside the arena. This says
nothing about whether an OS will actually return that packet. -/
theorem Packet.realize (w : Window) (u : State) (r : Reply) : ∃ reply, Packet w u r reply := by
  let data := kernel (view w u).mem r
  have fits : Bounded data := by
    intro i hi
    have old : (view w u).mem i < 2^64 := fullWord w hi u.mem
    unfold data kernel
    repeat' first | exact old | exact r.bounded i hi | split
  obtain ⟨raw,image⟩ := (Effect.exists_iff w u ⟨4,(view w u).mem,data⟩).mpr fits
  have dec : ∀ p, Decidable (OffRAM w p) := by intro p; unfold OffRAM; infer_instance
  letI := dec
  let bytes : Ram := fun p => if OffRAM w p then u.mem p else raw.mem p
  refine ⟨{raw.set .rax (UInt64.ofNat r.rc) with mem := bytes},Nat.mod_eq_of_lt r.rc_lt,
    image.df,?_,fun _ off => ite_eq_left off⟩
  intro i hi
  refine (word_eq (w := w) (x := bytes) ?_).trans (image.ram i hi)
  exact fun p hp => ite_eq_right (fun off => off i hi hp)

theorem Packet.mapped (os : Packet w u r reply) (input : Mapped w u.mem m) :
    Mapped w reply.mem (kernel m r) := by
  intro i hi
  have same (j) (hj : j < hostWords) : (view w u).mem j = m j := input j hj
  rw [os.ram i hi,kernel,kernel,same 9980 (by decide),same i hi]

/-- A raw return does not itself install the caller's result. -/
theorem Packet.untouched (os : Packet w u r reply) :
    w.word reply.mem (lower 9987) = w.word u.mem (lower 9987) := by
  rw [os.ram 9987 (by decide)]
  change kernel _ r 9987 = (view w u).mem 9987
  simp [kernel]

def stored (w : Window) (u reply : State) : State :=
  let y := resume u reply
  { y with mem := w.put y.mem (lower 9987) (y.reg .rax).toNat }

/-- Fetch 48 89 43 38 and execute the qword write with the *resumed*
registers and RAM. The disp8 is in bytes, not qwords. -/
theorem return_store (ok : verify bs = true) (w : Window) (u reply : State)
    (ptr : (u.reg .rbx).toNat = lower 9980) :
    Moves bs w.env 0x2eb (resume u reply) 0x2ef (stored w u reply) 1 := by
  have ea : address (resume u reply) .rbx 56 = lower 9987 := by
    change ((u.reg .rbx).toNat + 56) % 2^64 = _
    rw [ptr]; rfl
  refine .store (base := .rbx) (disp := 56) (src := .rax) (len := 4)
    (m := (stored w u reply).mem) (Dispatch.fetched ok rfl) ?_ .refl
  rw [ea,MemoryAccess.store,fullWrite w (by decide)]
  rfl

theorem store_frame (w : Window) (u reply : State) (p : Nat) (off : p ∉ w.ps (lower 9987)) :
    (stored w u reply).mem p = reply.mem p := encode_frame _ _ _ _ off

theorem Packet.byte (os : Packet w u r reply) (i : Nat) (hi : i < 8) :
    (stored w u reply).mem ((w.ps (lower 9987))[i]'(by rw [fullLength w (by decide)]; exact hi)) =
      UInt8.ofNat (r.rc / 256^i) := by
  rw [← os.rc]
  exact encode_byte _ (fullDistinct w (by decide)) reply.mem _ i (by rw [fullLength w (by decide)]; exact hi)

theorem Packet.result (os : Packet w u r reply) (input : Mapped w u.mem m) :
    Mapped w (stored w u reply).mem (Isa.upd (kernel m r) 9987 r.rc) := by
  have key : 9987 < hostWords := by decide
  intro i hi
  change w.word (w.put reply.mem (lower 9987) (reply.reg .rax).toNat) _ = _
  rw [os.rc,Isa.upd]
  by_cases eq : i = 9987
  · subst i; exact (fullPut w key _ _ r.rc_lt).trans (ite_eq_left rfl).symm
  · rw [ite_eq_right eq,w.disjoint (fullApart w key hi eq)]
    exact os.mapped input i hi

/-- In particular the input to SYSCALL is independent of the reply. -/
abbrev atSyscall (x : State) (s : St) := prepared x (Isa.upd s.mem 9999 4)

theorem Packet.effect (os : Packet w (atSyscall x s) r reply)
    (input : Mapped w x.mem (sys s r).before) :
    Effect w x (sys s r) (stored w (atSyscall x s) reply) := by
  refine ⟨os.result input,?_,rfl,os.df,?_⟩
  · intro q h
    exact (resume_live _ reply h).trans (prepared_live _ _ h)
  · intro p off _
    exact (store_frame _ _ reply p (off 9987 (by decide))).trans (os.frame p off)

end FormLang.Stage2.HostPort.Raw
