import Lean
import FormLang.Backend.X64TsoCfgGpMemory

/-! Real guarded bytes, not instruction-index steps. One iteration stores a
nontrivial 64-bit payload, drains, sees an intervening zero publication and
branches back. The raw emitted body also goes to objdump in check-m4.sh. -/
namespace FormLang.Backend.X64.TsoCfg.Gp.ByteRegression
open Isa Sys.Tso Control.Fence Fenced

private def loop : List Control.Instr :=
  [.effect (.basic (.st 1 0)), .effect (.basic (.ld 2 1)), .branchZero 2 0]

private def code : List UInt8 := [
  0xe9,0,0,0,0, 0x4d,0x8d,0x34,0xf7, 0x49,0x89,0x3e, 0x0f,0xae,0xf0,
  0x4d,0x8d,0x34,0xf7, 0x49,0x8b,0x16, 0xe9,0,0,0,0, 0x48,0x85,0xd2,
  0x0f,0x84,0xdc,0xff,0xff,0xff]

private theorem emitted : Alloc.emit loop = some code := by decide +kernel

/-- Removing REX.W yields a 32-bit MOV, not a harmless shorter encoding.
Mutate the LEA scale, the full drain and the signed target independently. -/
example : Fenced.read (code.set 9 0x41) 9 = some (.stn 4 T 7,3) ∧
    Fenced.read (code.set 19 0x41) 19 = some (.ldz 4 2 T,3) ∧
    Fenced.read (code.set 8 0xb7) 5 = none ∧ Fenced.read (code.set 14 0xe8) 12 = none ∧
    Fenced.read (code.set 32 0xdd) 30 = some (.jz (-35),6) := by decide +kernel

example : [code.set 9 0x41,code.set 19 0x41,code.set 8 0xb7,code.set 14 0xe8,
    code.set 32 0xdd,code.take 35,code ++ [0xc3]].all (fun b => Alloc.emit loop != some b) := by
  rw [emitted]; decide +kernel

example : Alloc.emit [.effect (.basic (.st 1 13))] = none := rfl
example : Alloc.emit [.effect (.basic (.stw .b4 1 0))] = none := rfl
example : Alloc.emit [.effect (.basic (.ldw .b1 2 1))] = none := rfl
example : Alloc.emit [.effect (.basic (.li 2 W64))] = none := by decide +kernel
example : Fenced.read code 36 = none ∧ Fenced.read code (-1) = none := by decide +kernel
example : Span (W64-8) := span (by decide) (by decide)

private def payload := 0xfedcba9876543210
private def zero : Nat → Nat := fun _ => 0
private def sourceCpu : Control.Cpu := ⟨loop,0,upd (upd zero 0 payload) 1 6,[]⟩
private def source : Control.Machine := ⟨[sourceCpu],zero⟩

private theorem images : Alloc.Images source (fun _ => code) := by
  intro j hj; cases j
  · exact emitted
  · simp [source] at hj

private theorem entry : Alloc.Entry 4096 source zero := by
  refine ⟨rfl,by decide,rfl,fun _ _ => (by decide : 0 < W64),?_,?_⟩
  · intro t ht a _ _; cases List.mem_singleton.mp ht
    simp only [sourceCpu,upd,zero]; split <;> (try split) <;> decide
  · intro t ht; cases List.mem_singleton.mp ht; rfl

/-- Alignment is not implied by successful encoding. Address fitting must
also include the entire dynamic word, not just the base register. -/
example : ¬ Alloc.Entry 4097 source zero := fun h => (by decide : 4097 % 8 ≠ 0) h.aligned
example : ¬ Safe (W64-8) source := by
  intro fit
  have addr : TsoRefine.va (W64-8) 6 + 7 < W64 :=
    (fit _ (.stop _) _ (.head _) sourceCpu (.head _) (.basic (.st 1 0)) rfl).2.1
  exact (by decide : ¬ TsoRefine.va (W64-8) 6 + 7 < W64) addr

private def Stable (t : Control.Cpu) := t.image = loop ∧ t.regs 0 = payload ∧ t.regs 1 = 6 ∧
  ∀ w ∈ t.buf, w.2 < W64

private def Inv (s : Control.Machine) := (∀ p, s.mem p < W64) ∧ ∀ t ∈ s.cpus, Stable t

private theorem local_stable {t m u n} (h : Stable t) (mem : ∀ p, m p < W64)
    (step : Control.Local t m u n) : (∀ p, n p < W64) ∧ Stable u := by
  cases step with
  | branch | jump => exact ⟨mem,h⟩
  | flush =>
    refine ⟨fun p => ?_,h.1,h.2.1,h.2.2.1,fun w hw => h.2.2.2 w (.tail _ hw)⟩
    unfold upd; split
    · exact h.2.2.2 _ (.head _)
    · exact mem _
  | @effect p pc r b m o r' b' n atPC act =>
    obtain ⟨img,data,addr,buf⟩ := h
    dsimp only at img data addr buf; subst p
    rcases pc with _|_|_|pc <;> simp [loop] at atPC <;> subst atPC <;> cases act
    · refine ⟨mem,rfl,data,addr,fun w hw => ?_⟩
      rcases List.mem_append.mp hw with old | last
      · exact buf _ old
      · cases List.mem_singleton.mp last; simp only [data]; decide
    · exact ⟨mem,rfl,by simpa [upd] using data,by simpa [upd] using addr,buf⟩

private theorem safe : Safe 4096 source := by
  apply safe_of_inv Inv
  · refine ⟨fun _ => (by decide : 0 < W64),fun t ht => ?_⟩
    cases List.mem_singleton.mp ht
    exact ⟨rfl,rfl,rfl,by simp [sourceCpu]⟩
  · intro d e h act
    rcases act with (rfl | ⟨i,hi,u,n,step,rfl⟩) | ⟨cpus,words⟩
    · exact h
    · obtain ⟨mem,post⟩ := local_stable (h.2 _ (List.getElem_mem hi)) h.1 step
      refine ⟨mem,fun v hv => ?_⟩
      rcases List.mem_or_eq_of_mem_set hv with old | rfl
      · exact h.2 _ old
      · exact post
    · exact ⟨words,by rw [cpus]; exact h.2⟩
  · intro d h t ht o atPC
    obtain ⟨img,data,addr,buf⟩ := h.2 t ht
    rw [img] at atPC
    rcases pc : t.pc with _|_|_|pc <;> simp [loop,pc] at atPC <;> subst atPC <;>
      simp only [Supported,EffectFits,addr,data,true_and]
    · decide
    · exact ⟨by decide,readB_bound buf h.1⟩

private def u0 := projectCpu (compileCpu 4096 (instrument (Homes.allocateCpu sourceCpu)))
private def u5 := {u0 with pc := 5}
private def u9 := {u5 with pc := 9,regs := upd u5.regs T 4144}
private def pending := {u9 with pc := 12,buf := [(4144,payload)]}
private def clear := {pending with buf := []}
private def published := upd zero 4144 payload
private def u15 := {clear with pc := 15}
private def u19 := {u15 with pc := 19,regs := upd u15.regs T 4144}
private def u22 := {u19 with pc := 22,regs := upd u19.regs 2 0}
private def u27 := {u22 with pc := 27}
private def u30 := {u27 with pc := 30,zf := true}
private def back := {u30 with pc := 0}

private def one (u : ByteCpu) (m := zero) : ByteMachine := ⟨[u],m⟩
private theorem step {u v m n} (act : ByteLocal code u m v n) :
    ByteStep (fun _ => code) (one u m) (one v n) := .inl ⟨0,by simp [one],_,_,act,rfl⟩

private def schedule := [one u0,one u5,one u9,one pending,one clear published,
  one u15 published,one u19 published,one u19,one u22,one u27,one u30,one back]

private theorem iteration : Prefix.Trace (ByteStep (fun _ => code)) (one u0) schedule := by
  have a : ByteLocal code u0 zero u5 zero := .issue (.jump (o := 0) (n := 5) (by decide +kernel))
  have b : ByteLocal code u5 zero u9 zero :=
    .issue (.data (i := .leaS T GP 6) (n := 4) (by decide +kernel) .addr)
  have c : ByteLocal code u9 zero pending zero :=
    .issue (.data (i := .st T 7) (n := 3) (by decide +kernel) .store)
  have d : ByteLocal code pending zero clear published := .flush rfl
  have e : ByteLocal code clear published u15 published :=
    .issue (.data (i := .mfence) (n := 3) (by decide +kernel) .fence)
  have f : ByteLocal code u15 published u19 published :=
    .issue (.data (i := .leaS T GP 6) (n := 4) (by decide +kernel) .addr)
  have peer : ByteStep (fun _ => code) (one u19 published) (one u19) :=
    .inr ⟨rfl,fun _ => (by decide : 0 < W64)⟩
  have g : ByteLocal code u19 zero u22 zero :=
    .issue (.data (i := .ld 2 T) (n := 3) (by decide +kernel) .load)
  have h : ByteLocal code u22 zero u27 zero := .issue (.jump (o := 0) (n := 5) (by decide +kernel))
  have i : ByteLocal code u27 zero u30 zero := .issue (.test (r := 2) (n := 3) (by decide +kernel))
  have j : ByteLocal code u30 zero back zero :=
    .issue (.branch (o := -36) (n := 6) (by decide +kernel))
  exact .next (step a) (.next (step b) (.next (step c) (.next (step d) (.next (step e)
    (.next (step f) (.next peer (.next (step g) (.next (step h) (.next (step i)
      (.next (step j) (.stop _)))))))))))

/-- Untaken JZ falls off the body. MFENCE may not issue before the flush. -/
example : Issue code {u30 with zf := false} zero {u30 with zf := false,pc := 36} :=
  .branch (o := -36) (n := 6) (by decide +kernel)
example (v) : ¬ Issue code pending zero v := by
  have wait : Fenced.read code pending.pc = some (.mfence,3) := by decide +kernel
  intro act
  cases act with
  | data hit run => rw [wait] at hit; cases hit; cases run
  | test hit | branch hit | jump hit => rw [wait] at hit; cases hit

example : byteView published 4143 = 0 ∧ byteView published 4144 = 0x10 ∧
    byteView published 4151 = 0xfe ∧ byteView published 4152 = 0 ∧
    loadWord (byteView published) 4144 = payload := by decide +kernel

/-- The concrete emitted-byte run, not a separately chosen source witness,
contains the earlier source store and the peer value sampled at MOV. -/
theorem regression : ∃ ss, Prefix.Trace SourceStep source ss ∧
    Alloc.Stored 4096 (ss.take 3) 4144 payload ∧
    ∃ s ∈ ss, ∃ t ∈ s.cpus, t.image[t.pc]? = some (.effect (.basic (.ld 2 1))) ∧
      s.mem 6 = 0 ∧ t.buf = [] := by
  obtain ⟨ss,run,pairs,words⟩ := Alloc.certified images entry safe iteration
  have fifo := (words 3 (one pending) rfl).2 pending (.head _)
  refine ⟨ss,run,(fifo.2 4144 payload (.head _)).2.2,?_⟩
  obtain ⟨s,hs,h⟩ := pairs.right_mem (one u19) (by simp [schedule])
  have h0 : 0 < s.cpus.length := by rw [h.observations.2.1]; decide
  obtain ⟨b,c,origin,empty,_⟩ := h.load 0 h0 (by decide) (a := T) (r := 2) (n := 3)
    (by decide +kernel)
  have b1 : b = 1 := by
    obtain ⟨q,hq,_,lea⟩ := origin.lea
    have size : blen (.leaS T GP q) = 4 := by simp [blen,enc,leaSib,(home_lt hq).2,GP]
    rw [size] at lea
    have actual : Fenced.read code 15 = some (.leaS T GP 6,4) := by decide +kernel
    cases actual.symm.trans lea
    exact homeO_inj hq (by rfl : homeO 1 = some 6)
  have c2 := homeO_inj origin.dataHome (by rfl : homeO 2 = some 2)
  subst b c
  refine ⟨s,hs,_,List.getElem_mem h0,origin.source,by rw [h.observations.1]; rfl,?_⟩
  rw [(h.observations.2.2 0 h0 (by decide)).1] at empty
  simpa [TsoRefine.liftQ] using empty

open Lean in
run_meta do
  for n in #[``Fenced.Layout.trace_iff, ``Fenced.Cells.local_effect, ``Alloc.emitted_trace,
      ``Alloc.Sample.decoded, ``Alloc.Sample.observations, ``Alloc.Sample.address,
      ``Alloc.Sample.load, ``Alloc.Sample.store, ``Alloc.certified, ``regression] do
    let axs ← collectAxioms n
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError m!"unapproved axiom in {n}: {ax}"
    logInfo m!"{n}: {axs}"

def writeLoop (path : String) : IO Unit := do
  let some bytes := Alloc.emit loop | throw (IO.userError "allocated loop rejected")
  unless bytes == code do throw (IO.userError "unexpected allocated loop bytes")
  IO.FS.writeBinFile path ⟨bytes.toArray⟩

end FormLang.Backend.X64.TsoCfg.Gp.ByteRegression

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected output path")
  FormLang.Backend.X64.TsoCfg.Gp.ByteRegression.writeLoop path
