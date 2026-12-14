import FormLang.Backend.X64Service
import FormLang.Backend.X64Placement
import FormLang.Backend.X64ResetBytes
import FormLang.Architecture.PairedImage

/-!
# One admitted image, two independent projections

For the service ingress profile (gas = length), get the guest's result from
its own ELF input words, not a supplied ISA simulation. Addresses in the
execution model are shifted by KBASE. This is *not* a proof that the
supervisor establishes this view or preserves it across physical interrupts.
-/
namespace FormLang.Backend.X64.PairedService
open Isa Sys KService KInvoke KBootPages Placement Architecture

structure Input (b : ByteArray) (t : Tenant) (q : Request) : Prop where
  image : PairedImage.accept b
  job : layout b t
  len : q.code.length ≤ 256
  input : entry b (root t + 4) 0 = q.input.toNat
  count : entry b (root t + 4) 1 = q.code.length
  gas : entry b (root t + 4) 2 = q.code.length
  payload : ∀ j, j < q.code.length → entry b (root t + 4) (3+j) = loadCode q.code j

/-- Only the four argument registers and the ABI stack pointer are fixed.
Other registers and memory can be different for each job and request. The projection
onto the backend direct-map model runs in supervisor mode (`cpl := 0`), since its direct
map is supervisor-only. -/
private def projectAt (stackTop : Nat) (b : ByteArray) (t : Tenant) (x : XSt) : XSt :=
  { x with df := false, m := { x.m with
      cpl := 0
      mem := view b t (fun j => x.m.mem j % W)
      reg := fun r =>
        if r = 7 then entry b (root t + 4) 0 else
        if r = 6 then base t else
        if r = 2 then entry b (root t + 4) 1 else
        if r = 1 then entry b (root t + 4) 2 else
        if r = RSP then stackTop else x.r r % W } }

abbrev project := projectAt sp

def source (b : ByteArray) (t : Tenant) (x : XSt) : MSt :=
  ⟨fun i => (project b t x).r ((homeO i).getD 0),isaMem b t (fun j => x.m.mem j % W)⟩

private theorem as_word (b : ByteArray) (t : Tenant) (rest : Nat → Nat) (j : Nat)
    (hj : j < 256) : isaMem b t rest (base t + j) = entry b (root t + 4) (3+j) := by
  unfold isaMem
  exact payload_word b t rest hj

private theorem word_fit {b t q} (h : Input b t q) (x : XSt) (r : Nat) : (project b t x).r r < W := by
    have lo : 256 < W := by decide
    have count := Nat.lt_of_le_of_lt h.len lo
    have arg := Nat.lt_trans q.input.toNat_lt lo
    unfold XSt.r project projectAt
    dsimp only
    repeat' split
    · rw [h.input]; exact arg
    · cases t <;> decide
    · rw [h.count]; exact count
    · rw [h.gas]; exact count
    · exact stack.2.1
    · exact Nat.mod_lt _ (by decide)
private theorem loaded {b t q} (h : Input b t q) (x : XSt) : Loaded q (base t) (source b t x) := by
  refine ⟨h.len,?_,?_,?_,?_,?_⟩
  · exact h.input
  · rfl
  · exact h.count
  · exact h.gas
  · intro j hj
    simp only [source,as_word b t _ j (Nat.lt_of_lt_of_le hj h.len), h.payload j hj]

private theorem stack_ok {y : XSt} (hs : y.r RSP = sp) (df : y.df = false) (ip : UInt64) :
    X86.KBASE + 48 ≤ y.r RSP ∧ Hardware.SysVLeaf.entry (proj y ip) := by
  refine ⟨?_,?_,df⟩
  · rw [hs]; exact stack.1
  · change (UInt64.ofNat (y.r RSP)).toNat % 16 = 8
    rw [hs]; decide

private theorem homes (y : XSt) (r u : Nat) (hu : homeO r = some u) :
    y.r u = y.r ((homeO r).getD 0) := by rw [hu]; rfl

private theorem enter {b t q} (h : Input b t q) (y : XSt) (ip : UInt64) (rest : Nat → Nat)
    (hm : y.m.mem = view b t rest) (hw : ∀ j, rest j < W)
    (hs : y.r RSP = sp) (df : y.df = false) (fit : ∀ u, y.r u < W) (sup : y.m.cpl ≠ 3)
    (l : Loaded q (base t) ⟨fun i => y.r ((homeO i).getD 0),isaMem b t rest⟩) :
    Service.Entry q (base t) ⟨fun i => y.r ((homeO i).getD 0),isaMem b t rest⟩ y ip := by
  have mem := memory hm hw
  have valid := stack_ok hs df ip
  exact ⟨l, span hs t h.len, valid.1, homes y,
    fun r _ _ => fit ((homeO r).getD 0), mem.1, mem.2, valid.2, sup⟩

private theorem contents (b : ByteArray) (t : Tenant) (x : XSt) :
    (project b t x).m.mem = view b t (fun j => x.m.mem j % W) := by
  simp only [project, projectAt]

private theorem pointer (b : ByteArray) (t : Tenant) (x : XSt) (top : Nat) :
    (projectAt top b t x).r RSP = top := by simp [projectAt,XSt.r,RSP]

private theorem direction (b : ByteArray) (t : Tenant) (x : XSt) :
    (project b t x).df = false := rfl

theorem start_ok {b t q} (h : Input b t q) (x : XSt) (ip : UInt64) :
    Service.Entry q (base t) (source b t x) (project b t x) ip := by
  unfold source
  exact enter h (project b t x) ip (fun j => x.m.mem j % W) (contents b t x)
    (fun _ => Nat.mod_lt _ (by decide)) (pointer b t x sp) (direction b t x) (word_fit h x) (by simp [projectAt]) (loaded h x)

set_option maxRecDepth 4096 in
private theorem invoke_length : Invoke.expected.length = 370 := by decide

theorem linked {b : ByteArray} (h : PairedImage.accept b) :
    b.extract 0x19050 (0x19050+370) = ⟨Invoke.expected.toArray⟩ ∧
    b.extract 0x1cb0 (0x1cb0+100) = ⟨Scrub.resetBytes.toArray⟩ := by
  obtain ⟨bytes,eq,_,body⟩ := PairedImage.linked h 0x19050 (.ok ⟨Invoke.expected.toArray⟩)
    (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  obtain ⟨reset,er,_,tail⟩ := PairedImage.linked h 0x1cb0 (encodeAll Scrub.reset)
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  rw [Scrub.reset_encodeAll] at er
  cases eq; cases er
  simp only [ByteArray.size, List.size_toArray, invoke_length, Scrub.reset_decoded.1] at body tail
  exact ⟨body,tail⟩

theorem execute {b t q} (h : Input b t q) (x : XSt) (ip : UInt64) :
    Invoke.Decodes Invoke.program Invoke.expected ∧
    ∃ y n, XSteps Invoke.program 0 (project b t x) Service.stop y n ∧
      Service.Post q (project b t x) ip y n := Service.execute (start_ok h x ip)

/-- No requirement that the peer's input, stack, registers or output agree. -/
theorem same_receipt {b b' t t' q x x' y y' n n'} (a : Input b t q) (d : Input b' t' q)
    (r : XSteps Invoke.program 0 (project b t x) Service.stop y n)
    (r' : XSteps Invoke.program 0 (project b' t' x') Service.stop y' n') :
    Service.reply (project b t x) y = Service.reply (project b' t' x') y' := by
  exact (Service.every_return (start_ok a x 0) r).response.trans
    (Service.every_return (start_ok d x' 0) r').response.symm


/-- Evaluate a bounded job directly from its immutable PT_LOAD data. The
outer option rejects malformed headers. An illegal instruction returns an
ordinary invalid response. Never use an unbounded length as fuel. -/
def predict (b : ByteArray) (t : Tenant) : Option Response :=
  let word := entry b (root t + 4)
  if word 0 < 256 ∧ word 1 ≤ 256 ∧ word 2 ≤ 256 then
    some (((KGuest.interpret (fun j => word (3+j)) (word 0) 0 (word 1) (word 2)).map
      UInt8.ofNat).elim .invalid Response.result)
  else none

theorem prediction {b t q} (h : Input b t q) :
    predict b t = some ((engine q.input q.code).elim .invalid Response.result) := by
  have e := KGuest.interpret_span (fun j => entry b (root t+4) (3+j))
    (loadCode q.code) q.input.toNat 0 q.code.length q.code.length
    (by simpa only [Nat.zero_add,Nat.min_self] using h.payload)
  simp only [predict,h.input,h.count,h.gas,q.input.toNat_lt,h.len,and_self,ite_true,e,engine]

/-- Every completed modeled wrapper execution for the ingress profile must
return the same response as the bounded checker on its own image. -/
theorem predicted_return {b t q x y n} (h : Input b t q)
    (r : XSteps Invoke.program 0 (project b t x) Service.stop y n) :
    predict b t = some (Service.reply (project b t x) y) := by
  rw [(Service.every_return (start_ok h x 0) r).response, prediction h]

end FormLang.Backend.X64.PairedService
