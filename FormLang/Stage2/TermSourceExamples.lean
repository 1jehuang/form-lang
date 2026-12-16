import FormLang.Stage2.TermSourceQuote
import FormLang.Stage2.TermSourceGuards
import FormLang.Stage2.TermSourceNames
import FormLang.Stage2.TermKernelExamples

/-!
Executable regression checks only. None is a premise of the proofs for
arbitrary jobs. The input is the combined LF-separated job, not a token
list, name table, or already expanded action sequence.
-/
namespace FormLang.Stage2.TermSource.Regression
open TermKernel

private def plain := parse .small (TermQuote.expand ⟨[],[],[]⟩)

private def client := ascii "def U : Type := (fun (X : Type) => X) Prop\ntheorem id : forall (P : U), P -> P by term fun (P : U) (h : P) => h"

-- The exact 23 pairs of the independently specified kernel example,
-- including both global reads and the anonymous arrow's de Bruijn shift.
#guard (plain client).map Frame.words == some TermKernel.Regression.client
#guard (plain client).map Frame.names == some [ascii "U", ascii "id"]
#guard (plain client).map (fun f => verdict .small f.words) == some (2,1)

-- A local shadows the global in the body, not its own domain.
#guard (plain (ascii "def X:Type:=Prop\ndef F:X->X:=fun(X:X)=>X")).map Frame.words ==
  some [12, 0,1, 0,0, 7,0, 2,1, 3,0, 2,1, 4,0, 2,1, 3,0, 1,1, 5,0, 7,0]

-- ByteFold.form and ImageWords.form, with all three actual folds under
-- their corresponding types. Zero payload octets are not terminators.
private def reflected := [10].intercalate (List.map ascii [
  "def ByteFold : Type4 := forall (B : Type2) (L : Type3), (B -> B) -> (B -> B) -> B -> (B -> L -> L) -> L -> L",
  "def ImageFold : Type4 := forall (W : Type2) (I : Type3), (W -> W) -> (W -> W) -> W -> (W -> W -> W -> W -> I -> I) -> I -> I",
  "def source : ByteFold := @source", "def payload : ByteFold := @payload",
  "def image : ImageFold := @image"])

private def data : TermQuote.Snapshot := ⟨[0,2,0,0], [65,10], [0x80ff0001,0,0x73]⟩

#guard (parse .hosted (TermQuote.expand data) reflected).map (fun f => verdict .hosted f.words) ==
  some (5,1)
#guard (plain reflected).isNone
#guard (parse .hosted (TermQuote.expand {data with source := [0]}) reflected).isNone

private def nested (depth : Nat) := ascii "def T : Type := " ++ List.replicate depth 40 ++
  ascii "Prop" ++ List.replicate depth 41

#guard (plain (nested 128)).isSome && (plain (nested 129)).isNone
#guard (plain (client ++ [10])).isNone && (plain (client ++ [0])).isNone
#guard ["def A : Type := A", "def a : Type := b\ndef b : Type := Prop",
  "def A : Type := Prop\ndef A : Type := Prop", "def x : Type := (fun (a : Type) => a) a",
  "def Type0 : Type := Prop", "def x : Type31 := Prop", "def x : Type := Prop(Prop)",
  "def x : Type := fun (X : Type), X", "def x : Type := @image0"].all
    (fun s => (plain (ascii s)).isNone)

-- Syntax succeeds, but a non-propositional theorem fails at the second
-- row, before a well-formed trailing declaration can affect the result.
#guard (plain (ascii "def A : Type := Prop\ntheorem bad : Type by term Prop\ndef B : Type := A")).map
  (fun f => verdict .small f.words) == some (2,0)

end FormLang.Stage2.TermSource.Regression
