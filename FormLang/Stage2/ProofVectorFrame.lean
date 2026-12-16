import FormLang.Stage2.NamedVector
import FormLang.Stage2.ProofDelivery

/-! The counted slices used in compile.form's stage_rows, stage_payload
and stage_table loops. A single final RAM supplies the ISA, payload, and
*every* absolute relocation entry including the terminal one. This is the
copy algorithm on counted cells, not execution of the copying host. -/
namespace FormLang.Stage2.ProofVector
open Backend.Rv64 Isa NativeBootstrap Simd.Relocation Simd.Relocation.VectorPlan
open NamedVector (Program Admitted)
open Artifact (Bytes)

variable {src : NamedParse.Bytes} {p : Program} {m : Nat → Nat}
  {xs : List RInstr} {rows : List (List Nat)} {input image body : Bytes}

def raw (m : Nat → Nat) := (NativePublication.words m).drop 5120

/-- The test in stage_table is <=, unlike the payload and record loops. -/
def table (m : Nat → Nat) := (List.range ((m LENW - SelfHost.OUT) / 4 + 1)).map
  fun i => m (NativePass.table + i)

def packet (ws : List Nat) (m : Nat → Nat) := frame ws (isaSnapshot m) (raw m) (table m)

theorem table_eq {rs : List Row} (r : Recorded (reserve rs) m) : table m = nativeTable rs := by
  unfold table nativeTable
  rw [r.cursor,Nat.add_sub_cancel_left,Nat.mul_div_cancel_left _ (by decide : 0 < 4)]
  apply List.ext_getElem
  · simp [Reloc.layout]
  intro k left h
  have hk := left
  simp only [List.length_map,List.length_range] at hk
  have ok : k ≤ (reserve rs).length := Nat.le_of_lt_succ hk
  apply Option.some.inj
  rw [← List.getElem?_eq_getElem left,← List.getElem?_eq_getElem h,List.getElem?_map,
    List.getElem?_range hk,List.getElem?_map,Array.getElem?_toList,Reloc.lookup _ _ ok]
  simp only [Option.map_some,r.layout _ ok]
  rfl

theorem raw_at {i : Nat} (lt : i < (raw m).length) :
    (raw m)[i] = m (NativePass.payload + i) := by
  simp only [raw, NativePublication.words, List.getElem_drop,List.getElem_map,List.getElem_range]
  rw [←Nat.add_assoc]; rfl

/-- Conditions enforced before and immediately after dispatch to slot 37.
These are the command counts, not predicates over the source parser. -/
structure Staged (ws : List Nat) (m : Nat → Nat) (n : Nat) (input : Bytes)
    (rows : List (List Nat)) (code : List Nat) : Prop where
  plan : 0 < ws.length ∧ ws.length ≤ 65536
  guard : NativePublication.formOK m n ∧ NativePublication.elfOK m
  width : 0 < (isaSnapshot m).length ∧ (isaSnapshot m).length ≤ 65536
  limit : (raw m).length = m 5242879 - 5248000
  room : 8500000 + (packet ws m).length ≤ 9000000
  transfer : HostPacking.pack 8 (packet ws m) = some input
  result : runWords (packet ws m) = some (rows,code)
  passed : 0 < rows.flatten.length ∧ rows.flatten.length ≤ (isaSnapshot m).length ∧
    status (runWords (packet ws m)) = (rows.flatten.length,0,rows.flatten.length + (raw m).length)

theorem raw_length (m : Nat → Nat) : (raw m).length = m 5242879 - 5248000 := by
  rw [raw,List.length_drop,NativePublication.words,List.length_map,List.length_range,
    NativePublication.count,Nat.sub_sub]
  rfl

theorem staged (h : Admitted src p) (r : Recorded (reserve p.image) m)
    (commit : Commit m p.text.length (compilerImage xs).data.toList)
    (emit : Emission p.image (raw m) rows input image body) :
    Staged p.records m p.text.length input rows (patched p.image (raw m)) := by
  obtain ⟨pos,len,atLeast,le,w,size⟩ := h.checked.valid.capacities h.capacity
  have bound := h.capacity
  have pkt : packet p.records m =
      frame (cells p.image) (assemble (reserve p.image)) (raw m) (nativeTable p.image) := by
    rw [packet,p.cells_eq,r.snapshot,table_eq r]
  have run := runWords_exact h.checked.valid (NamedVector.scalar_operands h.scalar.2.1)
    h.capacity emit.scalar
  rw [emit.compacted,Option.map_some,←pkt] at run
  refine ⟨?_,⟨commit.valid.1,commit.valid.2.1⟩,?_,raw_length m,?_,pkt.symm ▸ emit.packed,run,?_⟩
  · rw [←p.cells_eq]; omega
  · rw [r.snapshot]; omega
  · rw [pkt,frame]
    simp only [List.length_cons,List.length_append,emit.scalar.size.1,nativeTable,
      List.length_map,Reloc.layout,List.length_scanl]
    omega
  · rw [r.snapshot,run,status,emit.scalar.size.2,(compact_size emit.compacted).2]
    exact ⟨by omega,le,rfl⟩

/-- No independent oracle for any scalar field or output. The compiler
must have produced its *own* recorded layout and commit in this RAM. -/
theorem from_ram (h : Admitted src p) (r : Recorded (reserve p.image) m)
    (commit : Commit m p.text.length (compilerImage xs).data.toList)
    (lower : lowerA (reserve p.image) = .ok xs) (size : xs.length * 4 ≤ 0xec000) :
    ∃ rows input image body, Emission p.image (raw m) rows input image body ∧
      Staged p.records m p.text.length input rows (patched p.image (raw m)) := by
  have words : raw m = xs.map RInstr.encode := ProofGate.emitted_payload commit lower size
  have normal := ordinary (admission (C := reserve p.image) (k := 0) (rest := reserve p.image) lower).1
  have payload : ScalarPayload p.image (raw m) := by
    refine ⟨normal,?_⟩
    rw [Reloc.words_eq,Backend.Rv64.lower,lowerProgram,ite_eq_right (by simp [normal]),lower,words]
    rfl
  have reach := (payload_iff (NamedVector.admit h.lowered) h.checked.edges).mp ⟨_,payload⟩
  obtain ⟨ws,rs,i,a,b,emit⟩ := emit h.checked.valid (NamedVector.scalar_operands h.scalar.2.1)
    h.capacity h.checked.edges reach
  have eq : ws = raw m := Except.ok.inj (emit.scalar.emitted.symm.trans payload.emitted)
  subst ws
  exact ⟨_,_,_,_,emit,staged h r commit emit⟩

open NativePhysical NativeTrapRun

/-- One returned physical RAM after monitor execution. This is the scalar
compiler reserving the vector positions, not the patched application. -/
structure Scalar (hw : World) (counter : Nat) (p : Program) (m : Nat → Nat) : Prop where
  machine : ∃ data img v n b final, Artifact.codes data = p.text ∧ CompilerRun img data v n ∧
    Live hw (elf img).data.toList p.text (snapshot (Artifact.framed data)) counter 5554 n v b final ∧
    Corresponds final v ∧ m = ramCells final
  recorded : Recorded (reserve p.image) m
  committed : ∃ xs, lowerA (reserve p.image) = .ok xs ∧ xs.length * 4 ≤ 0xec000 ∧
    Commit m p.text.length (compilerImage xs).data.toList

theorem scalar {hw : World} (h : Admitted src p) (counter : Nat) (allowed : Reliable hw) :
    ∃ m, Scalar hw counter p m := by
  obtain ⟨ins,lower,_,size⟩ := h.scalar.2.1.native_bound
  obtain ⟨data,file,codes,span⟩ := NamedScalar.framed (code := reserve p.image) h.output
  have eq : Artifact.codes data = p.text := codes
  have parsed : Front.parse (Artifact.codes data) = some (.asm (reserve p.image)) := eq ▸ h.scalar.1
  have fit : Validated.WordsFit (Artifact.codes data) := eq ▸ h.scalar.2.2
  obtain ⟨img,v,n,run,recorded,committed,_⟩ := compile_dual span parsed fit lower size
  obtain ⟨b,final,live,related⟩ := run.live counter allowed
  rw [eq] at live
  have len : p.text.length = data.length := by rw [←eq, Artifact.codes,List.length_map]
  refine ⟨_,⟨data,img,v,n,b,final,eq,run,live,related,rfl⟩,recorded.ram related,
    ins,lower,size,?_⟩
  rw [len]
  exact committed.ram related

/-- In particular there is no postulated success of either the scalar
backend or the body, edge, operand and stage-frame checks. -/
theorem live {hw : World} (h : Admitted src p) (counter : Nat) (allowed : Reliable hw) :
    ∃ m rows input image body, Scalar hw counter p m ∧
      Emission p.image (raw m) rows input image body ∧
      Staged p.records m p.text.length input rows (patched p.image (raw m)) := by
  obtain ⟨cells,post⟩ := scalar h counter allowed
  obtain ⟨_,lower,size,commit⟩ := post.committed
  obtain ⟨_,_,_,_,out,stage⟩ := from_ram h post.recorded commit lower size
  exact ⟨_,_,_,_,_,post,out,stage⟩

end FormLang.Stage2.ProofVector
