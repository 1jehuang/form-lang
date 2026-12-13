import Lean
import FormLang.Backend.X64GuardFrame

namespace FormLang.Backend.X64.TsoCfg.GuardTrace.Regression
open Isa Sys.Tso Control.Fence

private def zero : Nat → Nat := fun _ => 0
private def one := upd zero 0 1
private def loop : List Control.Instr :=
  [.effect (.basic (.ld 0 1)), .effect (.basic (.st 1 0)), .branchZero 0 0]
private def source : Control.Machine := ⟨[⟨loop,2,zero,[(0,1)]⟩],zero⟩

private theorem inv : Control.Inv source := by
  refine ⟨fun _ => Nat.zero_le _,?_⟩
  intro u hu
  simp [source] at hu
  subst u
  refine ⟨?_,fun _ => Nat.zero_le _,?_⟩
  · intro o ho
    simp [loop] at ho
    rcases ho with rfl | rfl <;> trivial
  · intro w hw
    simp at hw
    subst w
    exact Nat.le_refl _

private def image : List XInstr :=
  [.mfence, .ld 0 1, .jmp 1, .st 1 0, .jmp 1, .test 0, .jz (-6)]
example : lower (place loop) = image := rfl

private def pending (pc : Int) (z : Bool) : Machine :=
  ⟨[⟨image,pc,zero,[(0,1)],z⟩],zero⟩
private def drained (pc : Int) (r : Nat → Nat) : Machine :=
  ⟨[⟨image,pc,r,[],true⟩],one⟩
private def samples := [pending 4 false, pending 5 false, pending 6 true,
  drained 6 zero, drained 0 zero, drained 1 zero, drained 2 one]

private theorem single {u v m n} (act : Local u m v n) :
    Step ⟨[u],m⟩ ⟨[v],n⟩ := ⟨0,by simp,v,n,act,rfl⟩

/-- Skip guard, TEST, flush, taken JZ to the loop's MFENCE guard, load. -/
theorem execution : Prefix.Trace Step (compileMachine (transform source)) samples := by
  change Prefix.Trace Step (pending 4 false) samples
  apply Prefix.Trace.next (single (.issue (.jump (o := 1) rfl rfl)))
  apply Prefix.Trace.next (single (.issue (.test (r := 0) rfl)))
  apply Prefix.Trace.next (single .flush)
  apply Prefix.Trace.next (single (.issue (.branch (o := -6) rfl rfl)))
  apply Prefix.Trace.next (single (.issue (.data (i := .mfence) rfl .fence)))
  apply Prefix.Trace.next (single (.issue (.data (i := .ld 0 1) rfl .load)))
  exact .stop _

theorem replay : ∃ ss, Prefix.Trace Sample source ss ∧ Prefix.Aligned Observes ss samples :=
  GuardTrace.compile_trace execution inv

private def pinned : List UInt8 := [
  0x0f,0xae,0xf0, 0x48,0x8b,0x01, 0xe9,0,0,0,0, 0x48,0x89,0x01,
  0xe9,0,0,0,0, 0x48,0x85,0xc0, 0x0f,0x84,0xe4,0xff,0xff,0xff]

theorem admitted : GuardTrace.admit loop pinned = true := by decide +kernel
example : GuardTrace.admit loop (pinned.drop 3) = false := by decide +kernel
example : GuardTrace.admit loop (pinned.set 24 0xe5) = false := by decide +kernel
example : GuardTrace.emit [.effect (.basic (.ld 16 1))] = none := by decide +kernel
example : GuardTrace.emit [.effect (.basic (.sub 1 2 3))] = none := by decide +kernel

-- Include a real nonempty source run starting at the first guard with
-- empty queues. The reached MOV is decoded at byte offset three.
private def clean : Control.Machine := ⟨[⟨loop,0,zero,[]⟩],zero⟩
private def atLoad : Machine := ⟨[⟨image,1,zero,[],false⟩],zero⟩

theorem decoded_load : (atLoad.cpus[0]).buf = [] ∧
    dec ((pinned.map UInt8.toNat).drop 3) = some (.ld 0 1,3) := by
  have ok : Control.Inv clean := by
    refine ⟨inv.1,?_⟩
    intro t ht
    obtain rfl := List.mem_singleton.mp ht
    exact ⟨(inv.2 _ (.head _)).1,fun _ => Nat.zero_le _,by simp [Control.QueueBounded]⟩
  have run : Prefix.Trace Step (compileMachine (transform clean))
      [compileMachine (transform clean),atLoad] :=
    .next (single (.issue (.data (i := .mfence) rfl .fence))) (.stop _)
  exact load_bytes run ok (by simp [clean]) (x := atLoad) (by simp) 0
    (by decide) (by decide) (bytes := pinned) admitted (rd := 0) (ra := 1) rfl

-- Virtual r16 and r1 are RAX and RSI, including the TEST and store.
private def virtualLoop : List Control.Instr :=
  [.effect (.basic (.ld 16 1)), .effect (.basic (.st 1 16)), .branchZero 16 0]
private def allocatedBytes := (pinned.set 5 6).set 13 6

theorem mapped : Homes.emit virtualLoop = some allocatedBytes := by decide +kernel
example : Homes.emit virtualLoop ≠ some pinned := by decide +kernel
example : Homes.emit [.branchZero 6 0] = none := by decide +kernel
example : Homes.emit [.effect (.basic (.st 0 22))] = none := by decide +kernel
example : Homes.emit [.effect (.basic (.ld 16 16))] ≠ none := by decide +kernel

private def original : Control.Machine := ⟨[⟨virtualLoop,0,zero,[]⟩],one⟩

theorem allocated_trace :
    let x := compileMachine (transform (Homes.allocate original))
    ∃ y z ss, Prefix.Trace Step x [x,y,z] ∧ z.mem 0 = 1 ∧
      Prefix.Trace Sample original ss ∧ Prefix.Aligned Homes.Observes ss [x,y,z] ∧
      ∃ u ∈ ss, ∃ cpu ∈ u.cpus, cpu.regs 16 = 1 := by
  intro x
  let a := x.cpus[0]
  let b := {a with pc := a.pc+1}
  let c := {b with pc := b.pc+1,regs := upd b.regs 0 (readB b.buf one (b.regs 6) % W64)}
  let y : Machine := ⟨[b],one⟩
  let z : Machine := ⟨[c],one⟩
  have tr : Prefix.Trace Step x [x,y,z] := by
    have e : Local a one b one := .issue (.data (i := .mfence) rfl .fence)
    have l : Local b one c one := .issue (.data (i := .ld 0 6) rfl .load)
    exact .next (single e) (.next (single l) (.stop _))
  have init : Control.Inv original := by
    refine ⟨?_,?_⟩
    · intro i; change one i ≤ 1; simp [one,upd,zero]; split <;> decide
    · intro t ht; obtain rfl := List.mem_singleton.mp ht
      refine ⟨?_,fun _ => Nat.zero_le _,by simp [Control.QueueBounded]⟩
      intro o ho; simp [virtualLoop] at ho
      rcases ho with rfl | rfl <;> trivial
  have images : Homes.Images original (fun _ => allocatedBytes) := by
    intro j hj; have : j = 0 := by simp [original] at hj; omega
    subst j; exact mapped
  obtain ⟨⟨ss,run,aligned⟩,_⟩ := Homes.checked_trace images init tr
  obtain ⟨u,hu,rel⟩ := aligned.right_mem z (by simp)
  obtain ⟨_,len,cpus⟩ := Homes.observations rel
  have h : 0 < u.cpus.length := by rw [len]; exact Nat.zero_lt_one
  refine ⟨y,z,ss,tr,rfl,run,aligned,u,hu,_,List.getElem_mem h,?_⟩
  exact ((cpus 0 h Nat.zero_lt_one).1 16 0 rfl).trans rfl

private def wide (addr value : Nat) : Control.Machine :=
  ⟨[⟨virtualLoop,0,upd zero 1 addr,[]⟩],upd zero addr value⟩

/-- Non-Boolean addresses and payloads survive allocation, a real guard
and a decoded load. The physical home of source r16 is RAX. -/
theorem wide_trace (addr value : Nat) (ha : addr < W64) (hv : value < W64) :
    let s := wide addr value
    let x := compileMachine (transform (Homes.allocate s))
    ∃ y z ss, Prefix.Trace Step x [x,y,z] ∧
      Prefix.Trace Sample s ss ∧ Prefix.Aligned Homes.Observes ss [x,y,z] ∧
      ∃ u ∈ ss, ∃ cpu ∈ u.cpus, cpu.regs 16 = value := by
  intro s x
  let m := upd zero addr value
  let a : Cpu := ⟨lower (place (virtualLoop.map Homes.assign)),0,
    Homes.initRegs (upd zero 1 addr),[],false⟩
  have init : x = ⟨[a],m⟩ := rfl
  let b := {a with pc := a.pc+1}
  let c := {b with pc := b.pc+1,regs := upd b.regs 0 (readB b.buf m (b.regs 6) % W64)}
  let y : Machine := ⟨[b],m⟩
  let z : Machine := ⟨[c],m⟩
  have tr : Prefix.Trace Step x [x,y,z] := by
    rw [init]
    have e0 : fetchX (lower (place (virtualLoop.map Homes.assign))) 0 = some .mfence := by decide +kernel
    have e1 : fetchX (lower (place (virtualLoop.map Homes.assign))) 1 = some (.ld 0 6) := by decide +kernel
    have e : Local a m b m := .issue (.data (i := .mfence) e0 .fence)
    have l : Local b m c m := .issue (.data (i := .ld 0 6) e1 .load)
    exact .next (single e) (.next (single l) (.stop _))
  have inv : WordInv s := by
    refine ⟨?_,?_⟩
    · intro j; change upd zero addr value j < W64
      unfold upd; split; exact hv; exact (by decide : 0 < W64)
    · intro t ht; obtain rfl := List.mem_singleton.mp ht
      refine ⟨?_,?_,by simp⟩
      · intro o ho; simp [virtualLoop] at ho
        rcases ho with rfl | rfl <;> trivial
      · intro j; change upd zero 1 addr j < W64
        unfold upd; split; exact ha; exact (by decide : 0 < W64)
  have imgs : Homes.Images s (fun _ => allocatedBytes) := by
    intro j hj; have : j = 0 := by simp [s,wide] at hj; omega
    subst j; exact mapped
  obtain ⟨⟨ss,run,aligned⟩,_⟩ := Homes.checked_trace_words imgs inv tr
  obtain ⟨u,hu,rel⟩ := aligned.right_mem z (by simp)
  obtain ⟨_,len,cpus⟩ := Homes.observations rel
  have h : 0 < u.cpus.length := by rw [len]; exact Nat.zero_lt_one
  refine ⟨y,z,ss,tr,run,aligned,u,hu,_,List.getElem_mem h,?_⟩
  apply ((cpus 0 h Nat.zero_lt_one).1 16 0 rfl).trans
  have addrEq : b.regs 6 = addr := by
    change Homes.initRegs (upd zero 1 addr) 6 = addr
    unfold Homes.initRegs
    rw [show (List.range 22).find? (fun i => homeO i == some 6) = some 1 by decide]; rfl
  change readB [] m (b.regs 6) % W64 = value
  rw [addrEq]
  change m addr % W64 = value
  simp [m,upd,Nat.mod_eq_of_lt hv]

example := wide_trace 0x101130 0xffffffffffffffff (by decide) (by decide)
example : ¬ WordInv (wide 0 W64) := by
  intro h
  exact Nat.lt_irrefl W64 (h.1 0)

-- Word 7 is at byte address 4152, not 7 or 4103. R1 lives in RSI.
private def ptr : Base.Mask := fun r => r == 1
private def rebased : Control.Machine := wide 7 65535
private def bytes := upd zero 4152 65535

private theorem prepared : Base.Ready 4096 ptr rebased bytes := by
  refine ⟨rfl,?_,?_,⟨?_,?_⟩,?_,?_⟩
  · funext a
    change upd zero 7 65535 a = upd zero 4152 65535 (4096+8*a)
    simp [upd,zero,show 4096+8*a = 4152 ↔ a = 7 by omega]
  · intro a; simp [bytes,upd,zero,W64]; split <;> decide
  · intro a; simp [rebased,wide,upd,zero,W64]; split <;> decide
  · intro u hu; obtain rfl := List.mem_singleton.mp hu
    refine ⟨?_,?_,by simp⟩
    · intro o ho; simp [virtualLoop] at ho; rcases ho with rfl | rfl <;> trivial
    · intro a; simp [upd,zero,W64]; split <;> decide
  · intro u hu; obtain rfl := List.mem_singleton.mp hu; decide
  · intro u hu i hi; obtain rfl := List.mem_singleton.mp hu
    simp [ptr] at hi; subst i; decide

example : Base.allowed ptr (.effect (.basic (.ld 1 1))) = false := rfl
example : Base.allowed ptr (.effect (.basic (.st 1 1))) = false := rfl
example : Base.allowed ptr (.branchZero 1 0) = false := rfl
example : ¬ Base.Ready 4097 ptr rebased bytes := fun h => (by decide : 4097%8 ≠ 0) h.aligned
example : ¬ Base.Ready 4096 ptr (wide (2^61) 0) zero := by
  intro h
  have bad := h.addresses _ (.head _) 1 rfl
  exact (by decide +kernel : ¬ TsoRefine.va 4096 (2^61) + 7 < W64) bad

private def setupBytes : List UInt8 := [
  0x49,0xbf,0,0x10,0,0,0,0,0,0, 0x49,0x8d,0x34,0xf7,
  0x49,0xbf,0,0,0,0,0,0,0,0]

theorem setup_matches : Base.emitSetup 4096 ptr = some setupBytes := by decide +kernel
example : Base.emitSetup 4097 ptr = none := by decide +kernel
example : Base.emitSetup (2^64) ptr = none := by decide +kernel
example : Base.emitSetup 4096 ptr ≠ some (setupBytes.set 13 0x77) := by decide +kernel
example : Base.pointers (fun _ => true) = [0,1,2,3,5,6,7,8,9,10,11,12] := by decide +kernel

/-- Actual initial machine: address register r1 is word seven before setup. -/
theorem setup_handoff :
    let u := rebased.cpus[0]
    let x := flags (Homes.initRegs u.regs) false
    let y := execL (Base.setup 4096 ptr) x
    XSteps (Base.setup 4096 ptr ++ image) 0 x 3 y 3 ∧ x.r 6 = 7 ∧ y.r 6 = 4152 ∧
      y.m.mem = x.m.mem ∧ y.r GP = 0 := by
  intro u x y
  obtain ⟨run,regs,mem,_⟩ := Base.handoff prepared setup_matches u (.head _) x rfl image
  change y.r = _ at regs
  refine ⟨run,rfl,?_,mem,?_⟩ <;> rw [regs] <;> decide +kernel

private theorem rebased_images : Homes.Images rebased (fun _ => allocatedBytes) := by
  intro j hj; have : j = 0 := by simp [rebased,wide] at hj; omega
  subst j; exact mapped

theorem from_word :
    let p := Base.prepare 4096 ptr rebased bytes
    let x := compileMachine (transform (Homes.allocate p))
    ∃ y z jump store flush ss, Prefix.Trace Step x [x,y,z,jump,store,flush] ∧
      Prefix.Trace Sample rebased ss ∧
      Prefix.Aligned (Base.Observes 4096 ptr) ss [x,y,z,jump,store,flush] ∧
      store.cpus.head?.map Cpu.buf = some [(4152,65535)] ∧ flush.mem 4152 = 65535 ∧
      ∃ t ∈ ss, ∃ u ∈ t.cpus, u.regs 16 = 65535 := by
  intro p x
  let a := x.cpus[0]
  let b := {a with pc := a.pc+1}
  let c := {b with pc := b.pc+1,regs := upd b.regs 0 (readB b.buf bytes (b.regs 6) % W64)}
  let y : Machine := ⟨[b],bytes⟩
  let z : Machine := ⟨[c],bytes⟩
  let d := {c with pc := 3}
  let e := {d with pc := 4,buf := [(4152,65535)]}
  let jump : Machine := ⟨[d],bytes⟩
  let store : Machine := ⟨[e],bytes⟩
  let flush : Machine := ⟨[{e with buf := []}],upd bytes 4152 65535⟩
  have run : Prefix.Trace Step x [x,y,z,jump,store,flush] := by
    have f : Local a bytes b bytes := .issue (.data (i := .mfence) (by decide +kernel) .fence)
    have l : Local b bytes c bytes := .issue (.data (i := .ld 0 6) (by decide +kernel) .load)
    have skip : Local c bytes d bytes := .issue (.jump (o := 1) (by decide +kernel) rfl)
    have st : Local d bytes e bytes := by
      have eq : e = {d with pc := d.pc+1, buf := d.buf ++ [(d.regs 6,d.regs 0 % W64)]} := by
        have addr : d.regs 6 = 4152 := by decide +kernel
        have value : d.regs 0 % W64 = 65535 := by decide +kernel
        rw [addr,value]; rfl
      rw [eq]; exact .issue (.data (i := .st 6 0) (by decide +kernel) .store)
    have drain : Local e bytes {e with buf := []} (upd bytes 4152 65535) := .flush
    exact .next (single f) (.next (single l) (.next (single skip)
      (.next (single st) (.next (single drain) (.stop _)))))
  obtain ⟨ss,tr,rel,_⟩ := Base.certified prepared rebased_images (by simp [rebased,wide]) run
  obtain ⟨t,seen,obs⟩ := rel.right_mem z (by simp)
  obtain ⟨_,len,reg⟩ := Base.observations obs
  have ht : 0 < t.cpus.length := by rw [len]; exact Nat.zero_lt_one
  refine ⟨y,z,jump,store,flush,ss,run,tr,rel,rfl,by decide +kernel,t,seen,_,List.getElem_mem ht,?_⟩
  exact ((reg 0 ht Nat.zero_lt_one).1 16 0 rfl).trans (by decide +kernel)

private theorem covers : ∀ a, Base.Footprint 4096 ptr rebased a → a = 4152 := by
  rintro a ⟨u,hu,r,hr,rfl⟩
  obtain rfl := List.mem_singleton.mp hu
  simp [ptr] at hr; subst r; rfl

/-- A neighboring cell can vary without changing any observation of the
load/store loop, even at the sample with the buffered store or after flush. -/
theorem neighbor (secret : Nat) :
    ∃ xs ys, Prefix.Trace Step (Base.launch 4096 ptr rebased bytes) xs ∧
      Prefix.Trace Step (Base.launch 4096 ptr rebased (upd bytes 4160 secret)) ys ∧
      Prefix.Aligned (Base.SameView (· = 4152)) xs ys ∧
      (∃ z ∈ xs, z.cpus.head?.map Cpu.buf = some [(4152,65535)]) ∧
      ∀ z ∈ ys, z.mem 4160 = secret := by
  have empty : ∀ u ∈ rebased.cpus, u.buf = [] := by simp [rebased,wide]
  obtain ⟨y,z,jump,store,flush,_,path,_,_,buffer,_⟩ := from_word
  rw [← Base.launch_eq prepared empty] at path
  have alt := Base.replay prepared setup_matches rebased_images empty path
    (· = 4152) covers (upd bytes 4160 secret)
  have eq : (fun a => if a = 4152 then bytes a else upd bytes 4160 secret a) =
      upd bytes 4160 secret := by funext a; split <;> first | subst a; rfl | rfl
  rw [eq] at alt
  refine ⟨_,_,path,alt,?_,⟨store,by simp,buffer⟩,?_⟩
  · generalize [Base.launch 4096 ptr rebased bytes,y,z,jump,store,flush] = xs
    induction xs with
    | nil => exact .nil
    | cons x xs ih => exact .cons ⟨rfl,fun a ha => (ite_eq_left ha).symm⟩ ih
  · intro v hv
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp hv
    rfl

example : ¬ (∀ a, Base.Footprint 4096 ptr rebased a → a = 4160) := by
  intro bad
  have no := bad 4152 ⟨rebased.cpus[0],.head _,1,rfl,rfl⟩
  contradiction

private theorem uncons {x y : Machine} {ys : List Machine}
    (tr : Prefix.Trace Step x (x::y::ys)) : Step x y ∧ Prefix.Trace Step y (y::ys) := by
  cases tr with
  | next act tail =>
    cases tail with
    | stop => exact ⟨act,.stop _⟩
    | next step rest => exact ⟨act,.next step rest⟩

private theorem insertBeforeFlush {x y z jump store flush : Machine}
    (path : Prefix.Trace Step x [x,y,z,jump,store,flush])
    (P : Nat → Prop) [DecidablePred P] (m : Nat → Nat)
    (alt : Prefix.Trace Step (Base.replace P m x)
      ([x,y,z,jump,store,flush].map (Base.replace P m))) :
    Prefix.Trace (Base.Interleaved P) x
      [x,y,z,jump,store,Base.replace P m store,Base.replace P m flush] := by
  obtain ⟨a,tail⟩ := uncons path
  obtain ⟨b,tail⟩ := uncons tail
  obtain ⟨c,tail⟩ := uncons tail
  obtain ⟨d,_⟩ := uncons tail
  obtain ⟨_,other⟩ := uncons alt
  obtain ⟨_,other⟩ := uncons other
  obtain ⟨_,other⟩ := uncons other
  obtain ⟨_,other⟩ := uncons other
  obtain ⟨drain,_⟩ := uncons other
  have foreign : Base.Interleaved P store (Base.replace P m store) :=
    .inr ⟨rfl,fun _ ha => (ite_eq_left ha).symm⟩
  exact .next (.inl a) (.next (.inl b) (.next (.inl c) (.next (.inl d)
    (.next foreign (.next (.inl drain) (.stop _))))))

/-- Change the neighboring cell while the store is buffered. The same
flush still occurs, and the projected trace preserves the original memory
outside the footprint at every sample. -/
theorem mid_flush (secret : Nat) :
    ∃ xs, Prefix.Trace (Base.Interleaved (· = 4152)) (Base.launch 4096 ptr rebased bytes) xs ∧
      Prefix.Trace Base.Stutter (Base.launch 4096 ptr rebased bytes)
        (xs.map (Base.replace (· = 4152) bytes)) ∧
      ∃ v ∈ xs, v.mem 4160 = secret ∧ v.cpus.head?.map Cpu.buf = some [(4152,65535)] := by
  have empty : ∀ u ∈ rebased.cpus, u.buf = [] := by simp [rebased,wide]
  obtain ⟨y,z,jump,store,flush,_,path,_,_,buffer,_⟩ := from_word
  rw [← Base.launch_eq prepared empty] at path
  have alt := Base.replay prepared setup_matches rebased_images empty path
    (· = 4152) covers (upd bytes 4160 secret)
  have changed := insertBeforeFlush path (· = 4152) (upd bytes 4160 secret) alt
  obtain ⟨clean,_⟩ := Base.interference prepared setup_matches rebased_images empty
    (· = 4152) covers changed
  refine ⟨_,changed,clean,Base.replace (· = 4152) (upd bytes 4160 secret) store,?_,rfl,buffer⟩
  simp

example : ¬ Base.SameView (· = 4152) (Base.launch 4096 ptr rebased bytes)
    (Base.launch 4096 ptr rebased (upd bytes 4152 0)) := by
  intro changed
  have falseEq : (65535 : Nat) = 0 := changed.2 4152 rfl
  contradiction

open Lean in
run_meta do
  for n in #[``transform_inv, ``observations, ``GuardTrace.compile_trace, ``GuardTrace.load_drained, ``GuardTrace.decoded,
             ``GuardTrace.load_bytes, ``decoded_load, ``replay,
      ``WordInv.run, ``WordInv.safe, ``Homes.checked_trace_words, ``wide_trace,
      ``Base.footprint, ``Base.replay, ``Base.noninterference, ``neighbor, ``Base.interference, ``mid_flush,
      ``Base.setup_decoded, ``Base.handoff, ``Base.launch_trace, ``setup_matches, ``setup_handoff,
      ``Base.certified, ``Base.checked_trace, ``Base.observations, ``Base.address, ``from_word,
      ``Homes.checked_trace, ``Homes.observations, ``mapped, ``allocated_trace] do
    let axs ← collectAxioms n
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError m!"unapproved axiom in {n}: {ax}"
    logInfo m!"{n}: {axs}"

end FormLang.Backend.X64.TsoCfg.GuardTrace.Regression
