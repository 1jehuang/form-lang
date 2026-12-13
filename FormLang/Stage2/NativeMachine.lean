import FormLang.Stage2.NativeBootBytes
import FormLang.Stage2.NativeBootStub
import FormLang.Stage2.NativeReport
import FormLang.Stage2.NativeAccess
import FormLang.Stage2.NativeSafetyKernel

/-! Cold start of the generated RV64 compiler, through its monitor
report and poweroff request. The trap transition models a supervisor ECALL
with no intervening interrupts. Monitor UART writes are not Form RAM accesses. -/
namespace FormLang.Stage2.NativeBootstrap
open Backend.Rv64 NativeBootStub

/-- Explicit trap convention: supervisor ECALL sets mcause=9 and mepc to
its own address. The instruction trapping does not increment minstret. -/
def trapCSR (t : State) (n : Nat) (csr : Nat) : Nat :=
  if csr = CSR_MCAUSE then 9
  else if csr = CSR_MEPC then t.pc + 4*5554
  else if csr = CSR_MINSTRET then (t.retired+n) % W
  else t.csr csr

/-- All code fragments and page table words are selected from one ELF. The
physical loading of the source cells is represented by `cold`. -/
def MachineRun (file : Artifact.Bytes) (counter : Nat) (u : RSt) : Prop :=
  ∃ bootCode trapCode P t n v,
    bootWords file = some bootCode ∧ handlerWords file = some trapCode ∧
    tableWords file = some (pageTables.toList.flatMap fun x => [x,0]) ∧
    decodePayload file = some P ∧
    run bootCode (reset (cold selfText) counter) = some t ∧
    NativeBootStub.Ready (cold selfText) t ∧
    RSteps P 0 t.cpu 5554 v n ∧ fetchR P 5554 = some .ecall ∧
    NativeMonitor.Steps trapCode (trapCSR t n) 0 v 142 u 7 ∧
    u.mem = v.mem ∧ u.rd 11 = UART_PA ∧
    (∃ last, NativeReport.Run 142 u 199 last
      (NativeReport.output (wr ((trapCSR t n CSR_MINSTRET : Int) - t.csr CSR_MSCRATCH)))) ∧
    output (targetMemory GP_VA u) = file ∧
    Commit (targetMemory GP_VA u) selfText.length file

def MachineGeneration (file : Artifact.Bytes) (counter : Nat) := ∃ u, MachineRun file counter u

private theorem linked_generation {P : List RInstr} (size : P.length * 4 ≤ 0xec000)
    (g : Generation (compilerImage P).data.toList) (counter : Nat) :
    MachineGeneration (compilerImage P).data.toList counter := by
  obtain ⟨code,v,n,dec,exec,halt,bytes,commit⟩ := g
  obtain ⟨t,start,ready⟩ := boot_correct (cold selfText) counter
  obtain ⟨u,dispatch,delta,uart,_,_,mem⟩ := NativeMonitor.handler_dispatch (trapCSR t n) v
  have changed : targetMemory GP_VA u = targetMemory GP_VA v := by
    funext a; unfold targetMemory; rw [mem]
  refine ⟨u,_,_,code,t,n,v,reload_boot P size,reload_handler P size,reload_tables P size,
    dec,start,ready,?_,halt,?_,mem,uart,?_,?_,?_⟩
  · rw [ready.entry]; exact exec
  · exact dispatch
  · obtain ⟨last,report⟩ := NativeReport.success u uart (by rw [delta]; unfold wr; omega)
    rw [delta] at report
    exact ⟨last,report⟩
  · rw [changed]; exact bytes
  · rw [changed]; exact commit

/-- The same ELF is reproduced for any initial retired-instruction counter. -/
theorem machine_of_safe (safe : ReachableSafe seedCode Resource.memoryEnd 0 (initialForm selfText)) :
    ∃ img, image seedCode = .ok img ∧ ∀ counter,
      MachineGeneration (elf img).data.toList counter := by
  obtain ⟨img,eq,g⟩ := reboot_of_safe safe
  obtain ⟨P,_,len,words⟩ := seed_lowered
  have he := NativeElf.image_eq _ _ words (by rw [List.length_map,len]; decide)
  have same := Except.ok.inj (eq.symm.trans he)
  rw [same] at g
  refine ⟨_,he,?_⟩
  intro counter
  exact linked_generation (P := P) (by rw [len]; decide) g counter

theorem machine_fixed_point {fuel} (h : checkMapped fuel = true) :
    ∃ img, image seedCode = .ok img ∧ ∀ counter,
      MachineGeneration (elf img).data.toList counter :=
  machine_of_safe (checkCold_sound (mapped_sound h).1)

/-- An unconditional, kernel-checked prefix: load the reference ELF, boot
its own stub, decode its payload and execute the expansion of 512 Form steps.
No dynamic checker result, symbolic initial state or setup premise is needed. -/
theorem machine_prefix (counter : Nat) :
    ∃ img bootCode P t pc s c n v,
      image seedCode = .ok img ∧ bootWords (elf img).data.toList = some bootCode ∧
      decodePayload (elf img).data.toList = some P ∧
      run bootCode (reset (cold selfText) counter) = some t ∧
      NativeBootStub.Ready (cold selfText) t ∧
      SRun seedCode Resource.memoryEnd 0 (initialForm selfText) pc s c n ∧
      c.get .instr = 512 ∧ RSteps P 0 t.cpu (start seedCode pc.toNat) v n ∧
      Rel GP_VA Resource.memoryEnd s v := by
  obtain ⟨P,pc,s,c,n,v,ok,trace,count,exec,rel⟩ := cold_target_prefix
  obtain ⟨Q,hq,len,words⟩ := seed_lowered
  have same := Except.ok.inj (hq.symm.trans ok)
  rw [same] at len words
  have size : P.length * 4 ≤ 0xec000 := by rw [len]; decide
  have he := NativeElf.image_eq _ _ words (by rw [List.length_map,len]; decide)
  obtain ⟨t,booted,ready⟩ := boot_correct (cold selfText) counter
  refine ⟨_,_,_,t,pc,s,c,n,v,he,reload_boot P size,decode_image ok size,booted,ready,
    trace,count,?_,rel⟩
  rw [ready.entry]; exact decoded_steps exec

/-- Stage an exact readback, then reboot from that output, not the input file. -/
def TwoGenerations (first second : Nat) : Prop :=
    ∃ img u, image seedCode = .ok img ∧ MachineRun (elf img).data.toList first u ∧
      output (targetMemory GP_VA u) = (elf img).data.toList ∧
      (∀ prior, NativePublication.finish (targetMemory GP_VA u) selfText.length prior
        (some (output (targetMemory GP_VA u))) true = (true,some (output (targetMemory GP_VA u)))) ∧
      MachineGeneration (output (targetMemory GP_VA u)) second

theorem twice_of_safe (safe : ReachableSafe seedCode Resource.memoryEnd 0 (initialForm selfText))
    (first second : Nat) : TwoGenerations first second := by
  obtain ⟨img,eq,gen⟩ := machine_of_safe safe
  obtain ⟨u,exec⟩ := gen first
  have firstRun := exec
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,out,commit⟩ := exec
  refine ⟨img,u,eq,firstRun,out,?_,by rw [out]; exact gen second⟩
  intro prior
  rw [out,commit prior _ true,ite_eq_left ⟨rfl,rfl⟩]

theorem machine_twice {fuel} (h : checkMapped fuel = true) (first second : Nat) :
    TwoGenerations first second := twice_of_safe (checkCold_sound (mapped_sound h).1) first second

end FormLang.Stage2.NativeBootstrap
