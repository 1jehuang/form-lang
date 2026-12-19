import Lean
import FormLang.Backend.X64TsoCfgGpAuthority

/-! A real guarded image: read one initialized input word, compute an output
index with ADD, then queue two writes into uninitialized output words. -/
namespace FormLang.Backend.X64.TsoCfg.Gp.AuthorityRegression
open Isa Sys.Tso Control.Fence Fenced Alloc.Authority
open Runtime.Memory (Valid)

private def prog : List Control.Instr :=
  [.effect (.basic (.ld 2 1)), .effect (.basic (.add 3 0 0)),
   .effect (.basic (.st 3 2)), .effect (.basic (.st 0 2))]

private def zero : Nat → Nat := fun _ => 0
private def cpu : Control.Cpu := ⟨prog,0,upd zero 0 1,[]⟩
private def src : Control.Machine := ⟨[cpu],zero⟩
private def win : Window := ⟨1,3⟩
private def cap : Nat → Nat
  | 0 => 1
  | 1 => 0
  | 3 => 2
  | _ => W64-1

private structure Fixture where
  token : Nat := 11
  size : Nat := 24
  live : Bool := true
  read : Bool := true
  write : Bool := true
  ready : Nat := 8

private def Fixture.grant (f : Fixture) : Grant :=
  ⟨⟨11,4096,f.size,f.live,f.read,f.write,false,fun p => 4096 ≤ p ∧ p < 4096+f.ready⟩, f.token⟩

private instance (f : Fixture) : DecidablePred f.grant.region.initialized := by
  intro p; change Decidable (4096 ≤ p ∧ p < 4096+f.ready); infer_instance

private def good : Fixture := {}
private def badRead : List Fixture :=
  [{token := 12}, {live := false}, {read := false}, {ready := 7}]
private def badWrite : List Fixture := [{write := false}, {size := 23}]

private theorem sourceOK : check win cap src := by decide
private theorem grantOK : checkGrant good.grant 4096 win := by decide

private def code : List UInt8 := [
  0xe9,0,0,0,0, 0x4d,0x8d,0x34,0xf7, 0x49,0x8b,0x16,
  0xe9,0,0,0,0, 0x48,0x8d,0x0c,0x3f,
  0xe9,0,0,0,0, 0x4d,0x8d,0x34,0xcf, 0x49,0x89,0x16,
  0xe9,0,0,0,0, 0x4d,0x8d,0x34,0xff, 0x49,0x89,0x16]

private def bytes (_ : Nat) := code
private theorem emitted : Alloc.emit prog = some code := by decide +kernel

private theorem images : Alloc.Images src bytes := by
  intro j hj
  cases j
  · exact emitted
  · simp [src] at hj

private theorem entry : Alloc.Entry 4096 src zero := by
  refine ⟨rfl,by decide,rfl,fun _ _ => (by decide : 0 < W64),?_,?_⟩
  · intro t ht a _ _; cases List.mem_singleton.mp ht
    simp only [cpu,upd,zero]; split <;> decide
  · intro t ht; cases List.mem_singleton.mp ht; rfl

private def payload := 0x8877665544332211
private def peer := upd zero 4096 payload
private def u0 := projectCpu (compileCpu 4096 (instrument (Homes.allocateCpu cpu)))
private def u5 := {u0 with pc := 5}
private def u9 := {u5 with pc := 9,regs := upd u5.regs T 4096}
private def u12 := {u9 with pc := 12,regs := upd u9.regs 2 payload}
private def u17 := {u12 with pc := 17}
private def u21 := {u17 with pc := 21,regs := upd u17.regs 1 2}
private def u26 := {u21 with pc := 26}
private def u30 := {u26 with pc := 30,regs := upd u26.regs T 4112}
private def u33 := {u30 with pc := 33,buf := [(4112,payload)]}
private def u38 := {u33 with pc := 38}
private def u42 := {u38 with pc := 42,regs := upd u38.regs T 4104}
private def halted := {u42 with pc := 45,buf := [(4112,payload),(4104,payload)]}
private def popped := {halted with buf := [(4104,payload)]}
private def published := upd peer 4112 payload

private def one (u : ByteCpu) (m := peer) : ByteMachine := ⟨[u],m⟩
private theorem issue {u m v} (act : Issue code u m v) : ByteStep bytes (one u m) (one v m) :=
  .inl ⟨0,by simp [one],_,_,.issue act,rfl⟩

private def beforeLoad (xs : List ByteMachine) := one u0 zero :: one u5 zero :: one u9 zero :: xs
private def beforeStore (xs : List ByteMachine) := beforeLoad
  (one u9 :: one u12 :: one u17 :: one u21 :: one u26 :: xs)
private def schedule := beforeStore [one u30,one u33,one u38,one u42,one halted,one popped published]

/-- A peer may change the value after LEA. The suffix may stop before MOV. -/
private theorem toLoad {xs} (tail : Prefix.Trace (ByteStep bytes) (one u9) xs) :
    Prefix.Trace (ByteStep bytes) (one u0 zero) (beforeLoad xs) := by
  have a : Issue code u0 zero u5 := .jump (o := 0) (n := 5) (by decide +kernel)
  have b : Issue code u5 zero u9 := .data (i := .leaS T GP 6) (n := 4) (by decide +kernel) .addr
  have changeMem : ByteStep bytes (one u9 zero) (one u9) :=
    .inr ⟨rfl,fun p => by simp only [one,peer,upd,zero]; split <;> decide⟩
  exact .next (issue a) (.next (issue b) (.next changeMem tail))

private theorem toStore {xs} (tail : Prefix.Trace (ByteStep bytes) (one u30) xs) :
    Prefix.Trace (ByteStep bytes) (one u0 zero) (beforeStore xs) := by
  have a : Issue code u9 peer u12 := .data (i := .ld 2 T) (n := 3) (by decide +kernel) .load
  have b : Issue code u12 peer u17 := .jump (o := 0) (n := 5) (by decide +kernel)
  have c : Issue code u17 peer u21 := .data (i := .lea 1 7 7) (n := 4) (by decide +kernel) .add
  have d : Issue code u21 peer u26 := .jump (o := 0) (n := 5) (by decide +kernel)
  have e : Issue code u26 peer u30 := .data (i := .leaS T GP 1) (n := 4) (by decide +kernel) .addr
  exact toLoad (.next (issue a) (.next (issue b) (.next (issue c) (.next (issue d)
    (.next (issue e) tail)))))

private theorem run : Prefix.Trace (ByteStep bytes) (one u0 zero) schedule := by
  have a : Issue code u30 peer u33 := .data (i := .st T 2) (n := 3) (by decide +kernel) .store
  have b : Issue code u33 peer u38 := .jump (o := 0) (n := 5) (by decide +kernel)
  have c : Issue code u38 peer u42 := .data (i := .leaS T GP 7) (n := 4) (by decide +kernel) .addr
  have d : Issue code u42 peer halted := .data (i := .st T 2) (n := 3) (by decide +kernel) .store
  have flush : ByteStep bytes (one halted) (one popped published) :=
    .inl ⟨0,by decide,_,_,.flush (a := 4112) (w := payload) (b := [(4104,payload)]) rfl,rfl⟩
  exact toStore (.next (issue a) (.next (issue b) (.next (issue c) (.next (issue d)
    (.next flush (.stop _))))))

private theorem readAttempt (q : Grant) : Attempted q bytes (one u9) (word q false 4096) :=
  ⟨0,by decide,.inl (decoded_iff.mpr ⟨false,T,2,3,by decide +kernel,rfl⟩)⟩
private theorem writeAttempt (q : Grant) : Attempted q bytes (one u30) (word q true 4112) :=
  ⟨0,by decide,.inl (decoded_iff.mpr ⟨true,T,2,3,by decide +kernel,rfl⟩)⟩
private theorem flushAttempt (q : Grant) : Attempted q bytes (one halted) (word q true 4112) :=
  ⟨0,by decide,.inr rfl⟩

/-- Both traces stop immediately before the operation under test. -/
theorem pre_attempts : Valid W64 (word good.grant false 4096) ∧
    Valid W64 (word good.grant true 4112) := by
  exact ⟨every_attempt images entry sourceOK grantOK (toLoad (.stop _))
      (List.mem_of_getElem? (i := 3) rfl) (readAttempt _),
    every_attempt images entry sourceOK grantOK (toStore (.stop _))
      (List.mem_of_getElem? (i := 8) rfl) (writeAttempt _)⟩

/-- The first pending address survived scratch reuse. The second store is
already authorized while still behind the head. Its flush need not happen. -/
theorem fifo : ∃ ss, Prefix.Trace SourceStep src ss ∧
    Pending 4096 good.grant (ss.take 12) 4112 payload ∧
    Pending 4096 good.grant (ss.take 12) 4104 payload ∧
    (∀ p v, (p,v) ∈ halted.buf → ∃ i < 12, ∃ d a b, ss[i]? = some d ∧
      schedule[i]? = some a ∧ schedule[i+1]? = some b ∧ Enqueue 4096 bytes 0 p v d a b ∧
      Attempted good.grant bytes a (word good.grant true p)) ∧
    loadWord (byteView published) 4112 = payload ∧
    Valid W64 (word good.grant true 4104) := by
  obtain ⟨ss,h⟩ := checked images entry sourceOK (checkGrant_iff.mp grantOK) run
  have cells := (h.cells 12 (one halted) rfl).2 halted (.head _)
  have first := h.flush (k := 12) (y := one halted) (j := 0) (p := 4112) (v := payload)
    (b := [(4104,payload)]) rfl (by decide) rfl
  have last := h.flush (k := 13) (y := one popped published) (j := 0) (p := 4104)
    (v := payload) (b := []) rfl (by decide) rfl
  refine ⟨ss,h.source,⟨first.1,first.2.1⟩,(cells.2 _ _ (.tail _ (.head _))).2.2,
    ?_,first.2.2.2.2,last.2.1⟩
  intro p v queued
  obtain ⟨i,lt,d,a,b,hd,ha,hb,enqueued⟩ := h.enqueued run (k := 12) (y := one halted)
    (j := 0) rfl (by decide) queued
  exact ⟨i,lt,d,a,b,hd,ha,hb,enqueued,enqueued.attempted _⟩

/-- A seven-byte initialization prefix omits exactly the last input byte.
A stale token, dead grant and absent read permission are separate controls. -/
theorem denied_read (f : Fixture) (bad : f ∈ badRead) :
    checkGrant f.grant 4096 win = false ∧
    Attempted f.grant bytes (one u9) (word f.grant false 4096) ∧
    ¬Valid W64 (word f.grant false 4096) := by
  rw [valid_word_iff]
  simp [badRead] at bad
  rcases bad with rfl | rfl | rfl | rfl <;> exact ⟨by decide,readAttempt _,by decide⟩

/-- Both store issue and publication still select the same write when the
grant is one byte short or lacks write permission. -/
theorem denied_write (f : Fixture) (bad : f ∈ badWrite) :
    checkGrant f.grant 4096 win = false ∧
    Attempted f.grant bytes (one u30) (word f.grant true 4112) ∧
    Attempted f.grant bytes (one halted) (word f.grant true 4112) ∧
    ¬Valid W64 (word f.grant true 4112) := by
  rw [valid_word_iff]
  simp [badWrite] at bad
  rcases bad with rfl | rfl <;> exact ⟨by decide,writeAttempt _,flushAttempt _,by decide⟩

/-- Numeric safety and even source confinement do not grant authority. In
each counterexample the last sample is reached without taking the bad step. -/
theorem counterexamples : Alloc.Images src bytes ∧ Alloc.Entry 4096 src zero ∧
    Safe 4096 src ∧ Confined win src ∧
    ∀ f ∈ badRead ++ badWrite, ∃ ys y e, Prefix.Trace (ByteStep bytes)
      (project (compileMachine 4096 (transform (Homes.allocate src)) zero)) ys ∧
      ys.getLast? = some y ∧ Attempted f.grant bytes y e ∧ ¬Valid W64 e := by
  obtain ⟨safe,bound⟩ := check_sound entry (by intro write; cases write <;> decide) sourceOK
  refine ⟨images,entry,safe,bound,fun f hf => ?_⟩
  rcases List.mem_append.mp hf with read | write
  · obtain ⟨_,attempted,invalid⟩ := denied_read f read
    exact ⟨_,_,_,toLoad (.stop _),rfl,attempted,invalid⟩
  · obtain ⟨_,attempted,_,invalid⟩ := denied_write f write
    exact ⟨_,_,_,toStore (.stop _),rfl,attempted,invalid⟩

/-- Reuse or revocation cannot be hidden by an earlier valid enqueue. -/
theorem stale_at_flush (q : Grant) (stale : q.gpToken ≠ q.region.token) :
    Attempted q bytes (one halted) (word q true 4112) ∧ ¬Valid W64 (word q true 4112) :=
  ⟨flushAttempt q,fun valid => stale valid.2.1⟩

/-- The write window cannot be shortened to two words. Neither the entry,
the sum nor a load result may be assigned a falsely small upper bound. -/
private def controls : Bool :=
  !check ⟨1,2⟩ cap src && !check win (upd cap 3 1) src && !check win (upd cap 2 7) src &&
  !check win cap ⟨[{cpu with regs := upd zero 0 2}],zero⟩ &&
  checkGrant ({good with read := false,ready := 0}).grant 4096 ⟨0,3⟩ &&
  checkGrant ({good with write := false}).grant 4096 ⟨1,0⟩

example : controls := by decide

open Lean in
run_meta do
  for n in #[``check_sound, ``checkGrant_iff, ``decoded_iff, ``certified, ``checked,
      ``every_attempt, ``History.flush, ``History.enqueued, ``Enqueue.attempted,
      ``pre_attempts, ``fifo, ``denied_read, ``denied_write, ``counterexamples, ``stale_at_flush] do
    let axs ← collectAxioms n
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError m!"unapproved axiom in {n}: {ax}"
    logInfo m!"{n}: {axs}"

private def expected (f : Fixture) (op : Runtime.Memory.Op) (p : Nat) :
    Option Runtime.Memory.Attempt → Bool
  | none => false
  | some e => decide (e.op = op ∧ e.addr = p ∧ e.width = 8 ∧ e.align = 8 ∧
      e.viaToken = f.token ∧ e.region.token = 11)

def regression : IO Unit := do
  let some bs := Alloc.emit prog | throw (IO.userError "GP image rejected")
  unless bs == code && check win cap src && checkGrant good.grant 4096 win && controls do
    throw (IO.userError "GP source, image or grant check failed")
  for f in badRead ++ badWrite do
    if checkGrant f.grant 4096 win then throw (IO.userError "bad GP grant accepted")
  for f in good :: (badRead ++ badWrite) do
    let q := f.grant
    unless expected f .read 4096 (decoded q bs u9) &&
        expected f .write 4112 (decoded q bs u30) &&
        expected f .write 4104 (decoded q bs u42) &&
        expected f .write 4112 (publication q u42) &&
        (decoded q bs halted).isNone && expected f .write 4112 (publication q halted) &&
        expected f .write 4104 (publication q popped) do
      throw (IO.userError "GP attempts changed, disappeared or used the wrong FIFO slot")
  IO.println "GP authority: 45 emitted bytes, 2 pending stores, 6 bad grants rejected"

end FormLang.Backend.X64.TsoCfg.Gp.AuthorityRegression

def main : IO Unit := FormLang.Backend.X64.TsoCfg.Gp.AuthorityRegression.regression
