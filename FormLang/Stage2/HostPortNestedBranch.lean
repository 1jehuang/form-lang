import FormLang.Stage2.HostPortGuestPrologue
import FormLang.Stage2.HostPortMachine

/-!
# The host arm of the checked private `invoke`

The 64-bit range and table tests use the actual request in RDX. The
32-bit comparison at 0x310 then *takes* the JAE over both guest MOVs,
including at equality (slot 20). Thus the saved host base and limit are
still live when the private bank is allocated. Use the existing immutable
RX decoder and byte-addressed `Invoke.tick` throughout.
-/
namespace FormLang.Stage2.HostPort.Nested
open Artifact (Bytes)
open LinuxExec (State bank)
open LinuxSeed (verify imageBase hostBase hostWords)
open Invoke (route fetched tick)

variable {bs : Bytes} {w : Window} {x : State} {id start ip : Nat} {ev : Event}
  {code : List Isa.Instr}

/-- No extraction, address or branch hypothesis is required from the caller. -/
theorem resolve_host (ok : verify bs = true) (lo : 20 ≤ id) (hi : id ≤ 63) :
    ∃ start code, Installed bs id start code := by
  obtain ⟨b,_,file⟩ := LinuxSeed.verify_iff.mp ok
  have inside : id ∈ b.modules.map LinuxSeed.Module.slot := by
    rw [(LinuxSeed.verified_slots ok file).1,List.mem_range']
    exact ⟨id-7,by omega,by omega⟩
  obtain ⟨⟨slot,code⟩,mem,eq⟩ := List.mem_map.mp inside
  change slot = id at eq
  subst slot
  obtain ⟨start,g⟩ := installed ok lo ((LinuxSeed.extract_exact file).mpr mem)
  exact ⟨start,code,g⟩

private theorem fits (g : Installed bs id start code) : imageBase+start < 2^64 := by
  obtain ⟨_,_,file,e,rfl⟩ := g.module
  have cap := (LinuxSeed.decode_exact.mp file).1.bounds.2.1
  have bound := Nat.le_trans e.stop.1 e.stop.2
  rw [(LinuxSeed.sections file).file] at bound
  unfold imageBase; omega

/-- Both failure edges are ruled out from the checked table, not from a
postulated intended destination of the indirect CALL. -/
private theorem lookup (g : Installed bs id start code) (hi : id ≤ 63)
    (cmd : (x.reg .rdx).toNat = id) (w : Window) :
    Invoke.Steps bs w.env 0x2f0 x 0x30b
      ((x.set .rbx (UInt64.ofNat (imageBase+start))).setFlags false false) 5 := by
  -- At slot 63 equality sets ZF rather than CF. Neither case takes JA.
  let a := x.setFlags (id < 63) (id = 63)
  let b := a.set .rbx (UInt64.ofNat (imageBase+start))
  have ok := g.verified
  refine .step (op := .cmp 64 63) (len := 4) (next := 0x2f4) (y := a) (fetched ok rfl) ?_ ?_
  · rw [tick,Dispatch.tick,Nat.mod_eq_of_lt (x.reg .rdx).toNat_lt,cmd]
  refine .step (op := .ja (-397)) (len := 6) (next := 0x2fa) (y := a) (fetched ok rfl) ?_ ?_
  · rcases Nat.lt_or_eq_of_le hi with lt | eq
    · simp [tick,a,State.setFlags,lt]
    · simp [tick,a,State.setFlags,eq]
  refine .step (op := .lookup 0x400800) (len := 8) (next := 0x302) (y := b) (fetched ok rfl) ?_ ?_
  · rw [tick,show (a.reg .rdx).toNat = id from cmd,Invoke.table bs (by omega : id < 64),g.address]; rfl
  refine .step (op := .testB) (len := 3) (next := 0x305) (y := b.setFlags false false)
    (fetched ok rfl) ?_ (.step (op := .je (-414)) (len := 6) (fetched ok rfl) rfl .refl)
  have nz : b.reg .rbx ≠ 0 := by
    have eq : (b.reg .rbx).toNat = imageBase+start := Nat.mod_eq_of_lt (fits g)
    intro bad
    rw [bad] at eq
    have : 0 = imageBase+start := eq
    unfold imageBase at this; omega
  rw [tick,UInt64.and_self,beq_eq_false_iff_ne.mpr nz]

/-- The zero flag varies between 20 and the higher commands. JAE uses
only carry. The register file is unchanged across these two instructions. -/
theorem branch (ok : verify bs = true) (w : Window) (lo : 20 ≤ (x.reg .rdx).toNat)
    (hi : (x.reg .rdx).toNat ≤ 63) :
    Invoke.Steps bs w.env 0x310 x 0x321 (x.setFlags false ((x.reg .rdx).toNat = 20)) 2 := by
  refine .step (op := .cmp 32 20) (len := 3) (next := 0x313)
    (y := x.setFlags false ((x.reg .rdx).toNat = 20)) (fetched ok rfl) ?_
    (.step (op := .jae 12) (len := 2) (fetched ok rfl) rfl .refl)
  rw [tick,Dispatch.tick,Nat.mod_eq_of_lt (by omega : (x.reg .rdx).toNat < 2^32),
    decide_eq_false (Nat.not_lt.mpr lo)]

private def primed (x : State) :=
  let u := Invoke.alloc x 216
  let v := (u.set .rbp (u.reg .rsp + 96)).set .rdi (u.reg .rsp)
  ((v.set .rax 0).setFlags false true).set .rcx 27

private theorem prime (ok : verify bs = true) (x : State) (w : Window) :
    Invoke.Steps bs w.env 0x321 x 0x337 (primed x) 5 := by
  let u := Invoke.alloc x 216
  let a := u.set .rbp (u.reg .rsp + 96)
  let b := a.set .rdi (u.reg .rsp)
  let c := (b.set .rax 0).setFlags false true
  refine .step (op := .alloc 216) (len := 7) (next := 0x328) (y := u) (fetched ok rfl) rfl ?_
  refine .step (op := .leaBP 96) (len := 5) (next := 0x32d) (y := a) (fetched ok rfl) rfl ?_
  refine .step (op := .copySP) (len := 3) (next := 0x330) (y := b) (fetched ok rfl) rfl ?_
  refine .step (op := .zeroA) (len := 2) (next := 0x332) (y := c) (fetched ok rfl) rfl ?_
  exact Invoke.one (op := .mov .rcx 27) (len := 5) ok rfl rfl

/-- The host invariant differs from `Invoke.Clearing` at both R15 and
R14. The physical saves and the 27 new homes use precisely the same cells. -/
structure Clearing {w : Window} (d : Deep w 248) (x : State) (start : Nat) (z : State)
    (i : Nat) : Prop where
  sp : (z.reg .rsp).toNat = w.sp-256+8
  bp : (z.reg .rbp).toNat = w.sp-256+8+96
  base : (z.reg .r15).toNat = hostBase
  limit : (z.reg .r14).toNat = hostWords
  df : z.df = false
  addr : (z.reg .rbx).toNat = imageBase+start
  keep12 : z.reg .r12 = x.reg .r12
  keep13 : z.reg .r13 = x.reg .r13
  saved : Invoke.Saved d x z.mem
  zero : z.reg .rax = 0
  count : (z.reg .rcx).toNat = 27-i
  di : (z.reg .rdi).toNat = bank (w.sp-256) i
  cleared : ∀ r, r < i → d.window.word z.mem (bank (w.sp-256) r) = 0

/-- Both the process entry and the command-port route arrive at the same
host prologue. Neither comparison flags, the port address in RAX, nor a
previous service request are needed for its first fifteen instructions. -/
theorem launch_prologue (d : Deep w 248) (g : Installed bs id start code) (hi : id ≤ 63)
    (cmdId : (x.reg .rdx).toNat = id) (sp : (x.reg .rsp).toNat = w.sp-8)
    (base : (x.reg .r15).toNat = hostBase) (limit : (x.reg .r14).toNat = hostWords)
    (df : x.df = false) :
    ∃ z, Invoke.Steps bs w.env 0x2f0 x 0x337 z 15 ∧ Clearing d x start z 0 := by
  let a := (x.set .rbx (UInt64.ofNat (imageBase+start))).setFlags false false
  have path : Invoke.Steps bs w.env 0x2f0 x 0x30b a 5 :=
    lookup (x := x) g hi cmdId w
  obtain ⟨y,pushes,top,keep,dir,saved⟩ := Invoke.save (x := a) g.verified d sp
  have cmd : (y.reg .rdx).toNat = id := by rw [keep .rdx (by decide)]; exact cmdId
  have taken := branch (x := y) g.verified w (by rw [cmd]; exact g.host) (by rw [cmd]; exact hi)
  have room := d.space
  have bankSP : (y.reg .rsp - 216).toNat = w.sp-256+8 := by
    have enough : (216 : UInt64) ≤ y.reg .rsp := by change 216 ≤ (y.reg .rsp).toNat; omega
    rw [UInt64.toNat_sub_of_le _ _ enough,top]
    change w.sp-32-216 = _; omega
  have bp : (y.reg .rsp - 216 + 96).toNat = w.sp-256+8+96 := by
    rw [UInt64.toNat_add,bankSP]
    have := w.canonical
    exact Nat.mod_eq_of_lt (by omega : w.sp-256+8+96 < 2^64)
  refine ⟨_,path.trans (pushes.trans (taken.trans (prime g.verified _ w))),bankSP,bp,?_,?_,
    dir.trans df,?_,keep .r12 (by decide),keep .r13 (by decide),
    ⟨saved.frame,saved.bp,saved.base,saved.limit⟩,rfl,rfl,bankSP,fun _ h => (Nat.not_lt_zero _ h).elim⟩
  · exact (congrArg UInt64.toNat (keep .r15 (by decide))).trans base
  · exact (congrArg UInt64.toNat (keep .r14 (by decide))).trans limit
  · exact (congrArg UInt64.toNat (keep .rbx (by decide))).trans (Nat.mod_eq_of_lt (fits g))

theorem prologue (req : Request bs w ev ip x) (d : Deep w 248)
    (g : Installed bs ev.command start code) (hi : ev.command ≤ 63) :
    ∃ z, Invoke.Steps bs w.env 0x2f0 (route x) 0x337 z 15 ∧ Clearing d x start z 0 := by
  obtain ⟨z,path,c⟩ := launch_prologue (x := route x) d g hi req.rdx req.sp req.base req.limit req.df
  exact ⟨z,path,c.sp,c.bp,c.base,c.limit,c.df,c.addr,c.keep12,c.keep13,
    ⟨c.saved.frame,c.saved.bp,c.saved.base,c.saved.limit⟩,c.zero,c.count,c.di,c.cleared⟩

end FormLang.Stage2.HostPort.Nested
