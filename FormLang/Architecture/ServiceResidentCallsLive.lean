import FormLang.Architecture.ServiceResidentCalls
import FormLang.Architecture.ServiceResidentImage
import FormLang.Architecture.ServicePilotLiveDecode
import FormLang.Architecture.ServicePilotTextFetch
import FormLang.Architecture.ServiceLoader

/-! The integrated resident check also pins BSS and both guest decoder
windows. Relate the ELF-decoded execution to decoding from the word memory
left by previous calls and retained at each actual Invoke prefix. Instruction
translation queries start from the prefix state but do not interleave their
poststates with the data execution. No instruction-cache or timing model. -/
namespace FormLang.Architecture.ServiceResidentCalls
open Backend.X64 Sys.KService
open BootByteWalk (Bytes word readLE)
open ServiceResidentImage (check parts)
open ServicePilotLoadedRun (load installed)
open ServicePilotLoadedText (fileOff window ingress decodeAt)
open ServicePilotCallWarm (prime)
open ServicePilotCallWarm renaming post → afterCall
open ServicePilotNormal (Execution guest)
open ServicePilotGuestDecode (leave)
open ServicePilotRecurring (counter)
open ServicePilotLiveDecode (Text)
open ServicePilotFetchResidue (xfetch fetchStep)

variable {b : ByteArray} {ram : Bytes} {x y z : XSt} {q : Request} {n m : Nat}

private theorem bss (h : check b) (ram : Bytes) (a k : Nat) (lo : 0x117000 ≤ a)
    (hi : a+k ≤ 0x117020) : readLE (load b ram) a k = 0 := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    have l := (parts h).2.1
    simp only [ServiceResidentImage.layout,decide_eq_true_eq] at l
    have clear : load b ram a = 0 := by
      simp only [load,(ServiceResidentPages.decoded (parts h).1).1,
        List.foldl_cons,List.foldl_nil,installed]
      rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left (by omega),ite_eq_right (by omega)]
    rw [readLE,clear,ih _ (by omega) (by omega)]
    rfl

/-- No assumption about the call counter or any other initial RAM. -/
theorem counter_zero (h : check b) (ram : Bytes) (x : XSt) : counter (initial b ram x) = 0 :=
  bss h ram 0x117018 8 (by decide) (by decide)

private theorem present {i : Nat} (fit : i < b.size) : b[i]? = some (b[i]?.getD 0) := by
  rw [getElem?_pos b i fit]
  rfl

private theorem textByte (h : check b) (ram : Bytes) (a : Nat) (lo : 0x200000 ≤ a)
    (hi : a < 0x2001a2) : b[fileOff a]? = some (load b ram a) := by
  have l := (parts h).2.1
  simp only [ServiceResidentImage.layout,decide_eq_true_eq] at l
  have fit : fileOff a < b.size := by unfold fileOff; omega
  have eq : load b ram a = b[fileOff a]?.getD 0 := by
    simp only [load,(ServiceResidentPages.decoded (parts h).1).1,
      List.foldl_cons,List.foldl_nil,installed]
    rw [ite_eq_left (by omega),ite_eq_left (by omega),l.2.2.2.2.2.1]
    rfl
  exact (present fit).trans (congrArg some eq.symm)

private theorem textWindow (h : check b) (ram : Bytes) (p stop : Nat) (lo : 0x200000 ≤ p)
    (ord : p ≤ stop) (hi : stop ≤ 0x2001a2) :
    window (load b ram) p stop = (b.extract (fileOff p) (fileOff stop)).data.toList := by
  have l := (parts h).2.1
  simp only [ServiceResidentImage.layout,decide_eq_true_eq] at l
  rw [show fileOff stop = fileOff p + (stop-p) by unfold fileOff; omega]
  refine ServiceLoader.block_eq (pa := p) (m := load b ram) (by unfold fileOff; omega) ?_
  intro j hj
  rw [← show fileOff (p+j) = fileOff p+j by unfold fileOff; omega,
    textByte h ram (p+j) (by omega) (by omega)]
  rfl

private theorem decode (h : check b) (ram : Bytes) {pc : Nat} (lo : 0x200030 ≤ pc) :
    decodeAt (load b ram) pc = ServicePilotInvokeBytes.decodeAt b pc := by
  have suffix : (window (load b ram) 0x200030 0x2001a2).drop (pc-0x200030) =
      window (load b ram) pc 0x2001a2 := by
    apply List.ext_getElem
    · simp only [window,List.length_drop,List.length_ofFn]; omega
    · intro j _ _
      simp only [window,List.getElem_drop,List.getElem_ofFn]
      exact congrArg (load b ram) (by omega)
  rw [decodeAt,← suffix,textWindow h ram 0x200030 0x2001a2 (by decide) (by decide) (by decide),
    List.map_drop]
  rfl

private theorem fileTrace (h : check b) (ram : Bytes) {p pc : Nat} :
    ServicePilotLoadedText.Trace (load b ram) p x pc y m ↔ ServicePilotInvokeBytes.Trace b p x pc y m := by
  constructor
  · intro t
    induction t with
    | done => exact .done
    | step lo pos hi d a _ ih => exact .step lo pos hi ((decode h ram lo).symm.trans d) a ih
  · intro t
    induction t with
    | done => exact .done
    | step lo pos hi d a _ ih => exact .step lo pos hi ((decode h ram lo).trans d) a ih

/-- Invoke has full-word reads, pops and pushes, no sub-word memory ops. -/
private def supported : XInstr → Bool
  | .st .. | .stn .. | .ldz .. => false
  | _ => true

private theorem stepText {p : Int} {i : XInstr} (f : fetchX Invoke.program p = some i)
    (ready : BootCacheWalk.Ready b .a x.m) (text : Text ram x) : Text ram (exec1 i x) := by
  have op : supported i := by
    have all : Invoke.program.all supported := by decide +kernel
    unfold fetchX at f
    split at f <;> try contradiction
    exact List.all_eq_true.mp all _ (List.mem_of_getElem? f)
  intro a lo hi
  have off : ServicePilotTlbReuse.Off a := by
    intro t j hj
    cases t <;> simp only [ServicePilotTlbReuse.tbase,Sys.KBootPages.root] <;> omega
  refine Eq.trans ?_ (text a lo hi)
  cases i <;> try rfl
  case cmovb => simp only [exec1]; split <;> rfl
  case ld rd ra => exact ServicePilotTlbReuse.load_frame ready rd ra a off
  case pop r => exact ServicePilotTlbReuse.load_frame ready r RSP a off
  case push r =>
    let s := (x.set RSP (x.r RSP-8)).m
    have hs : BootCacheWalk.Ready b .a s := ServicePilotGprRestore.ready_withReg ready _
    change (X86.step (.st RSP r) s).1.mem a = s.mem a
    by_cases low : s.reg RSP < X86.KBASE
    · exact ServicePilotTlbProject.store_frame hs RSP r low a off
        (by simp only [Sys.KBootPages.privateByte,Sys.KBootPages.root]; omega)
    · simp [X86.step,X86.xlate,Nat.le_of_not_lt low,hs.user]
  all_goals contradiction

/-- Readiness follows the real data path. A/D fills and any stack stores
on this path leave every guest text cell in that very memory unchanged. -/
private theorem pathText {j p : Int} (r : ServicePilotGuestDecode.Run b q x z n)
    (pre : XSteps Invoke.program 0 (afterCall x) p y m) (text : Text ram y)
    {u k} (seg : XSteps Invoke.program p y j u k) : Text ram u := by
  induction seg generalizing m with
  | refl => exact text
  | step f a _ ih =>
    have ready := ServicePilotInvokeReady.ready_prefix r.warm.ready (by rw [r.warm.rsp]; decide) pre
    exact ih (pre.trans (.one f a)) (stepText f ready text)

private theorem prefixText (h : check b) (r : ServicePilotGuestDecode.Run b q x z n)
    (text : Text (load b ram) x) {pc : Nat}
    (seg : ServicePilotLoadedText.Trace (load b ram) 0x200030 (afterCall x) pc y m) :
    Text (load b ram) y := by
  obtain ⟨_,_,_,_,path,_⟩ := ServicePilotGuestDecode.every_prefix (parts h).2.2.2.1.code r
    ((fileTrace h ram).1 seg)
  exact pathText r .refl (text.after_call r.warm) path

private theorem extend {p j pc k} (pre : ServicePilotLoadedText.Trace ram p x pc y k)
    (one : ServicePilotLoadedText.Trace ram pc y j z 1) :
    ServicePilotLoadedText.Trace ram p x j z (k+1) := by
  induction pre with
  | done => exact one
  | step lo pos hi d a _ ih => exact .step lo pos hi d a (ih one)

/-- No lifted PC or assumed reachable-state invariant is supplied by a live
decoder. Grow the already known prefix by one instruction at a time. -/
private theorem continue_iff (h : check b) (r : ServicePilotGuestDecode.Run b q x z n)
    (text : Text (load b ram) x) {p u pc k}
    (pre : ServicePilotLoadedText.Trace (load b ram) 0x200030 (afterCall x) p u k) :
    ServicePilotLiveDecode.Trace p u pc y m ↔
      ServicePilotLoadedText.Trace (load b ram) p u pc y m := by
  induction m generalizing p u k with
  | zero => constructor <;> intro seg <;> cases seg <;> exact .done
  | succ m ih =>
    have here := prefixText h r text pre
    constructor
    · intro seg
      cases seg with
      | step lo pos hi d a tail =>
        have same := (here.decode_eq lo).symm.trans d
        exact .step lo pos hi same a ((ih (extend pre (.step lo pos hi same a .done))).1 tail)
    · intro seg
      cases seg with
      | step lo pos hi d a tail =>
        exact .step lo pos hi ((here.decode_eq lo).trans d) a
          ((ih (extend pre (.step lo pos hi d a .done))).2 tail)

private theorem liveRun (h : check b) (r : ServicePilotGuestDecode.Run b q x z n)
    (text : Text (load b ram) x) : ServicePilotLiveDecode.Run (load b ram) x z n := by
  have entry := textWindow h ram 0x200000 0x200009 (by decide) (by decide) (by decide)
  have first := text.at_call r.warm
  have last := text.at_int r
  have code := (parts h).2.2.2.1.code
  refine ⟨first,?_,(continue_iff h r text .done).2 ((fileTrace h ram).2 r.bytes),
    ((text.at_ret r).decode_eq (by decide)).trans ((decode h ram (by decide)).trans r.ret),
    r.target,last,?_,fun {_ _ _} => continue_iff h r text .done,?_⟩
  · rw [first.ingress_eq,ingress,entry]; exact r.call
  · rw [last.ingress_eq,ingress,entry]; exact r.int
  · intro pc y k seg
    have mem := (continue_iff h r text .done).1 seg
    have here := prefixText h r text mem
    obtain ⟨_,le,_,j,path,pos,more⟩ := ServicePilotGuestDecode.every_prefix code r ((fileTrace h ram).1 mem)
    obtain ⟨_,i,len,d,lo,size,hi⟩ := ServicePilotInvokeBytes.every_prefix code path
    subst pc
    have eq := here.decode_eq lo
    refine ⟨here,eq,le,i,len,eq.trans ((decode h ram lo).trans d),lo,size,hi,?_⟩
    intro full
    rw [full,Nat.sub_self] at more
    cases more
    have final := (ServicePilotInvokeBytes.terminal code).1
    rw [final,r.ret] at d
    cases d
    exact ⟨final,rfl,rfl,rfl⟩

/-- At a prefix, the instruction translation is the identity, the fetched
cell is the originally loaded one and its selected byte is present in `b`. -/
def Fetch (b : ByteArray) (ram : Bytes) (x : XSt) : Prop :=
  ∀ a, 0x200000 ≤ a → a < 0x2001a2 → (xfetch x.m a).1 = some a ∧
    (fetchStep x.m (cell a)).1 = some (word (load b ram) (cell a)) ∧
    b[fileOff a]? = some (ServicePilotLiveDecode.bytes x a)

private theorem fetch (h : check b) (text : Text (load b ram) x) (t : ServicePilotTextFetch.Text x) :
    Fetch b ram x := by
  intro a lo hi
  have low : 0x200000 ≤ cell a := by unfold cell; omega
  have high : cell a < 0x2001a2 := by unfold cell; omega
  exact ⟨(t lo hi).1, (t low high).2.trans (congrArg some (text _ low high)),
    (textByte h ram a lo hi).trans (congrArg some (text.byte lo hi).symm)⟩

structure Decoded (b : ByteArray) (ram : Bytes) (x z : XSt) (n : Nat) : Prop where
  run : ServicePilotLiveDecode.Run (load b ram) x z n
  call : Fetch b ram (prime x)
  ret : Fetch b ram z
  int : Fetch b ram (leave z)
  every_prefix : ∀ {pc y k}, ServicePilotLiveDecode.Trace 0x200030 (afterCall x) pc y k →
    Fetch b ram y ∧ BootCacheWalk.Ready b .a y.m

private theorem decoded (h : check b) (e : ServicePilotGuestDecode.Entry b q x)
    (r : ServicePilotGuestDecode.Run b q x z n) (text : Text (load b ram) x) : Decoded b ram x z n := by
  have d := liveRun h r text
  refine ⟨d,fetch h d.primed (ServicePilotTextFetch.call e),
    fetch h (text.at_ret r) (ServicePilotTextFetch.ret e r),
    fetch h d.returned (ServicePilotTextFetch.interrupt e r),?_⟩
  intro pc y k seg
  have path := (fileTrace h ram).1 (d.trace_iff.mp seg)
  have code := (parts h).2.2.2.1.code
  exact ⟨fetch h (d.every_prefix seg).text (ServicePilotTextFetch.every_prefix code e r path),
    (ServicePilotGuestDecode.every_prefix code r path).1⟩

/-- The checked controller CALL has fall-through 0x11e713. Its normal guest
is decoded from this round's own memory, through RET and INT 129. Transfer
of control to the CALL site by the controller is outside the projection. -/
theorem Round.native (h : check b) {s} (r : Round b ram s x q y n) :
    let c := input x q s
    let mem := load b ram
    ServiceResidentImage.target b 0x11e70e = some 0x10040f ∧
    ∃ u v out k w, Execution b q c s.scratch mem s.gf u v out k ∧
      Decoded b ram (guest b c u) v k ∧
      XSteps Scrub.reset 0 (ServicePilotReset.enter
        (ServicePilotResetHits.prime (ServicePilotRetirement.callee b mem u v s.gf))) 28 w 11283 ∧
      ServicePilotReturn.finish b w = some (0x11e70e+5,out) ∧
      y = ServicePilotRestoreRaw.raw out c.m.mem ∧ n = k+3 := by
  obtain ⟨u,v,out,k,w,e,path,ret,raw,count⟩ := r.witness
  refine ⟨(ServiceResidentImage.call h (by simp [ServiceResidentImage.calls])).1,
    u,v,out,k,w,e,decoded h e.start.entry e.run ?_,path,ret,raw,count⟩
  intro a lo hi
  have := s.hi
  have := e.start.entry.small
  exact (e.start.prepared.controller a (by omega)).trans ((e.start.saved.controller a (by omega)).trans
    ((r.placement.outside a (by omega) (.inr (by omega))).trans (r.live.intact a (by omega) (.inr (by omega)))))

/-- The integrated image gate supplies both checks, the guest placement
and the initial zero call counter. `History.at_call` and `Round.native`
apply to each selected invocation of this very history. -/
theorem resident (h : check b) (ram : Bytes) (x : XSt) (f : Schedule) (qs : List Request)
    (small : ∀ q ∈ qs, q.code.length ≤ 256) :
    ∃ y n, History b ram f 0 (initial b ram x) qs (qs.map expected) y n ∧
      Result b ram (initial b ram x) qs (qs.map expected) y n ∧ counter y = qs.length % W64 := by
  obtain ⟨pages,_,_,ok,_⟩ := parts h
  obtain ⟨y,n,t,p⟩ := loaded pages ok ram x f qs small
  exact ⟨y,n,t,p,by rw [p.count,counter_zero h,Nat.zero_add]⟩

#print axioms Round.native
#print axioms resident

end FormLang.Architecture.ServiceResidentCalls
