import FormLang.Stage2.HostedDriverTableFold
import FormLang.Stage2.LinuxSeedSource
import FormLang.Stage2.ProofInboxRead

/-! Check the actual resource words, not just the module subset selected
by the seed manifest. A successful check reconstructs all rows and all
separators. No split, parse result or list of unique IDs is an input. -/
namespace FormLang.Stage2.HostedDriver.Table

def codes := LinuxSeed.resourceWords LinuxSeed.hostText

/-- Expose the exact UTF-8 list without computing an array by repeated
pushes. In particular this does not identify characters with bytes. -/
private theorem resource (s : String) : LinuxSeed.resourceWords s =
    (s.toList.flatMap String.utf8EncodeChar).map UInt8.toNat := by
  rw [LinuxSeed.resourceWords,String.toUTF8_eq_toByteArray,← String.utf8Encode_toList,
    List.utf8Encode,List.toList_data_toByteArray]

private theorem ascii {cs : List Char} (ok : ∀ c ∈ cs, c.toNat ≤ 127) :
    (cs.flatMap String.utf8EncodeChar).map UInt8.toNat = cs.map Char.toNat := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    have small := ok c (.head _)
    have enc : String.utf8EncodeChar c = [UInt8.ofNat c.toNat] := by
      exact ite_eq_left (show c.val.toNat ≤ 127 from small)
    rw [List.flatMap_cons,enc,List.singleton_append,List.map_cons,
      ih (fun x hx => ok x (.tail _ hx)),List.map_cons,UInt8.toNat_ofNat',Nat.mod_eq_of_lt (by omega)]

private def isDigit (c : Nat) := decide (48 ≤ c ∧ c ≤ 57)
private def body (c : Char) := decide (32 ≤ c.toNat ∧ c.toNat < 127)

private def readRow (prev : Nat) : List Char → Option (Row × List Char)
  | a :: b :: c :: sep :: xs =>
    let r : Row := ⟨a.toNat,b.toNat,c.toNat,(xs.takeWhile body).map Char.toNat⟩
    match xs.dropWhile body with
    | lf :: tail =>
      if sep.toNat == 32 && lf.toNat == 10 && isDigit r.a && isDigit r.b &&
          isDigit r.c && !r.value.isEmpty && prev < r.id then some (r,tail) else none
    | [] => none
  | _ => none

private theorem readRow_sound {prev xs r tail} (ok : readRow prev xs = some (r,tail)) :
    xs.map Char.toNat = r.raw ++ tail.map Char.toNat ∧ r.Valid ∧ prev < r.id ∧
      ∀ x ∈ r.raw, x ≤ 127 := by
  unfold readRow at ok
  split at ok <;> try contradiction
  next a b c sep rest =>
    split at ok <;> try contradiction
    next lf more cut =>
      dsimp only at ok
      split at ok <;> try contradiction
      next good =>
        simp only [Bool.and_eq_true,beq_iff_eq,isDigit,decide_eq_true_eq,Bool.not_eq_true',
          List.isEmpty_eq_false_iff] at good
        obtain ⟨⟨⟨⟨⟨⟨hs,hl⟩,ha⟩,hb⟩,hc⟩,ne⟩,gt⟩ := good
        cases ok
        have printable : ∀ x ∈ (rest.takeWhile body).map Char.toNat, 32 ≤ x ∧ x < 127 := by
          intro x hx
          obtain ⟨y,mem,rfl⟩ := List.mem_map.mp hx
          exact of_decide_eq_true (List.all_eq_true.mp (List.all_takeWhile (l := rest) (p := body)) y mem)
        refine ⟨?_,⟨ha,hb,hc,ne,?_⟩,gt,?_⟩
        · have eq := congrArg (List.map Char.toNat)
            (List.takeWhile_append_dropWhile (l := rest) (p := body))
          rw [cut,List.map_append,List.map_cons,hl] at eq
          simp only [List.map_cons,hs,Row.raw,List.cons_append,List.append_assoc,List.nil_append,eq]
        · intro x hx
          have := printable x hx
          omega
        · intro x hx
          simp only [Row.raw,List.mem_cons,List.mem_append] at hx
          by_cases m : x ∈ (rest.takeWhile body).map Char.toNat
          · have := printable x m; omega
          · simp only [m,List.not_mem_nil,or_false,false_or] at hx
            omega

/-- The fuel counts complete LF-terminated rows. Exhaustion succeeds only
at the exact end, with no ignored bytes. -/
private def readRows : Nat → Nat → List Char → Option (List Row)
  | 0, _, xs => if xs.isEmpty then some [] else none
  | n+1, prev, xs => (readRow prev xs).bind fun (r,tail) => (readRows n r.id tail).map (r :: ·)

private theorem readRows_sound {n prev xs rs} (ok : readRows n prev xs = some rs) :
    xs.map Char.toNat = raw rs ∧ Ordered prev rs ∧ rs.length = n ∧ ∀ x ∈ raw rs, x ≤ 127 := by
  induction n generalizing prev xs rs with
  | zero =>
    simp only [readRows,Option.ite_none_right_eq_some,List.isEmpty_iff,Option.some.injEq] at ok
    obtain ⟨rfl,rfl⟩ := ok
    exact ⟨rfl,.nil,rfl,fun _ h => by contradiction⟩
  | succ n ih =>
    rw [readRows,Option.bind_eq_some_iff] at ok
    obtain ⟨⟨r,tail⟩,head,more⟩ := ok
    obtain ⟨rest,rows,rfl⟩ := Option.map_eq_some_iff.mp more
    obtain ⟨eq,valid,gt,bound⟩ := readRow_sound head
    obtain ⟨suffix,ordered,count,small⟩ := ih rows
    rw [suffix] at eq
    refine ⟨eq,.cons valid gt ordered,congrArg Nat.succ count,?_⟩
    intro x mem
    exact (List.mem_append.mp mem).elim (bound x) (small x)

def Identifies (rs : List Row) (index id : Nat) (value : List Nat) : Prop :=
  ∃ r post, rs = rs.take index ++ r :: post ∧ r.id = id ∧ r.value = value

private def entry (rs : List Row) (index id : Nat) (value : List Nat) : Bool :=
  match rs.drop index with
  | r :: _ => r.id == id && r.value == value
  | [] => false

private theorem entry_sound {rs index id value} (hit : entry rs index id value = true) :
    Identifies rs index id value := by
  unfold entry at hit
  split at hit <;> try contradiction
  next r post cut =>
    have split := List.take_append_drop index rs
    rw [cut] at split
    exact ⟨r,post,split.symm,by simpa using hit⟩

def elfText : List Nat := [101,108,102]
def specText := "--spec".toList.map Char.toNat
def bytesText : List Nat := [98,121,116,101,115,41]
def carveText := "FormLang/KernelCarve.form".toList.map Char.toNat
def arg3Text := "arg3".toList.map Char.toNat
def dataFoldText :=
  "def @F_fold@P@I (__fk_x : @F@p@i) (__fk_R : @D@Y)@H : __fk_R@i := __fk_x __fk_R@G".toList.map Char.toNat

def unverifiedText :=
  "--unverified".toList.map Char.toNat

def runtimeClaimText :=
  "example : _root_.FormLang.Runtime.ReleaseContract.runtimeMinimum _root_.$P = $R := rfl".toList.map Char.toNat

def runtimeReceiptText :=
  "FormRuntimeWitness: exact bytes and axioms checked".toList.map Char.toNat

def missingProofText :=
  "missing implementation proof: use architecture 2, prove the whole @image or an affine result, or pass --unverified for unlinked code".toList.map Char.toNat

structure Literal (xs : List Nat) (rs : List Row) : Prop where
  exactWords : xs = raw rs
  ordered : Ordered 0 rs
  count : rs.length = 752
  size : xs.length = 32121
  small : ∀ x ∈ raw rs, x ≤ 127
  offset : (raw (rs.take 12)).length = 153
  suffix : Identifies rs 12 13 (Artifact.codes ProofInbox.suffix)
  elf : Identifies rs 9 10 elfText
  releaseSpec : Identifies rs 126 132 specText
  bytes : Identifies rs 135 141 bytesText
  carve : Identifies rs 292 299 carveText
  runtimeClaim : Identifies rs 404 559 runtimeClaimText
  runtimeReceipt : Identifies rs 424 579 runtimeReceiptText
  arg3 : Identifies rs 530 708 arg3Text
  dataFold : Identifies rs 100 102 dataFoldText
  unverified : Identifies rs 746 993 unverifiedText
  missingProof : Identifies rs 747 994 missingProofText

private def check (xs : List Char) : Bool :=
  (readRows 752 0 xs).any fun rs =>
    xs.length == 32121 && (raw (rs.take 12)).length == 153 &&
    entry rs 12 13 (Artifact.codes ProofInbox.suffix) &&
    entry rs 9 10 elfText && entry rs 126 132 specText && entry rs 135 141 bytesText &&
    entry rs 292 299 carveText && entry rs 404 559 runtimeClaimText &&
    entry rs 424 579 runtimeReceiptText && entry rs 530 708 arg3Text &&
    entry rs 100 102 dataFoldText &&
    entry rs 746 993 unverifiedText &&
    entry rs 747 994 missingProofText

private theorem check_sound {s : String} (ok : check s.toList = true) :
    ∃ rs, Literal (LinuxSeed.resourceWords s) rs := by
  rw [check,Option.any_eq_true] at ok
  obtain ⟨rs,rows,good⟩ := ok
  obtain ⟨eq,ordered,count,small⟩ := readRows_sound rows
  have bound : ∀ c ∈ s.toList, c.toNat ≤ 127 := by
    intro c hc
    exact small c.toNat (eq ▸ List.mem_map_of_mem hc)
  simp only [Bool.and_eq_true,beq_iff_eq,and_assoc] at good
  obtain ⟨size,offset,suffix,elf,releaseSpec,bytes,carve,claim,receipt,arg3,dataFold,unverified,missingProof⟩ := good
  rw [resource,ascii bound]
  exact ⟨rs,eq,ordered,count,(List.length_map _).trans size,small,offset,
    entry_sound suffix,entry_sound elf,entry_sound releaseSpec,entry_sound bytes,
    entry_sound carve,
    entry_sound claim,entry_sound receipt,entry_sound arg3,
    entry_sound dataFold,
    entry_sound unverified,
    entry_sound missingProof⟩

-- The only closed computation traverses 32121 characters and checks each
-- header against the preceding ID. No RAM states or ID pairs are enumerated.
set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem checked : check LinuxSeed.hostText.toList = true := by
  rw [LinuxSeed.hostText,String.toList_ofList]
  decide +kernel

theorem literal : ∃ rs, Literal codes rs := check_sound checked

theorem codes_length : codes.length = 32121 := by
  obtain ⟨_,h⟩ := literal
  exact h.size

end FormLang.Stage2.HostedDriver.Table
