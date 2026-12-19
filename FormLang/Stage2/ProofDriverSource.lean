import FormLang.Stage2.LinuxExecSeed
import FormLang.Stage2.LinuxPortBytes

/-! Pin the actual named driver and its invocation in `compile.form`. These
are exact source/seed identities, not a proof that the host-side ported
slots execute the algorithm, or that either path is reached at runtime. -/
-- Slot 21 is shared with the extended frontend. The slot 23 call below is
-- the mounted cold-stage caller; it does not itself enforce the new policy.
namespace FormLang.Stage2.ProofDriver
open LinuxSeed

def driver : Source := ⟨21,"bootstrap/proofs.form",include_str "../../bootstrap/proofs.form",true⟩
def caller : Source := ⟨23,"bootstrap/compile.form",include_str "../../bootstrap/core/compile.form",true⟩

private theorem named {bs s} (verified : verify bs = true) (listed : s ∈ sources)
    (isNamed : Source.named s = true) :
    ∃ p, NamedControl.Admitted s.raw p ∧ extract bs s.slot = some p.code := by
  obtain ⟨code,read,_,made⟩ := LinuxExec.verified_code verified listed
  rw [ite_eq_left isNamed] at made
  obtain ⟨p,ok,eq⟩ := made
  exact ⟨p,ok,read.trans (congrArg some eq)⟩

/-- Both named translations are determined by the verified ELF. In
particular neither a guessed slot number nor arbitrary code at 21 works. -/
theorem shipped {bs} (verified : verify bs = true) :
    (∃ p, NamedControl.Admitted driver.raw p ∧ extract bs 21 = some p.code) ∧
    (∃ p, NamedControl.Admitted caller.raw p ∧ extract bs 23 = some p.code) := by
  have d : driver ∈ sources := List.mem_of_getElem? (i := 14) rfl
  have c : caller ∈ sources := List.mem_of_getElem? (i := 16) rfl
  exact ⟨named verified d rfl,named verified c rfl⟩

-- Split by control-flow region for auditing. Strip only comments and blank
-- lines. Leave spacing, comparison directions, writes and branch order intact.
local macro "literalRows" "[" ss:str,* "]" : term => do
  return Lean.quote (ss.getElems.toList.map (fun s => s.getString.toList))

private def setupRows : List (List Char) :=
  literalRows ["registers job end image size checked base kind names text stop count p ch dst parser src words n goal index start budget",
   "[12005] = 0", "[12006] = 1", "[12007] = 0", "[12008] = 0", "[12009] = 0", "[12010] = 0",
   "[12011] = 0", "[12016] = 0", "p = 12020", "clear_results:", "[p] = 0", "p = p + 1",
   "if p <= 12046 goto clear_results", "job = [12000]", "end = [12001]", "image = [12002]", "size = [12003]",
   "if job > end goto halt", "if end > 16777216 goto halt", "if end - job > 1048576 goto halt",
   "if image > 16777216 goto halt", "if size > 524288 goto halt",
   "if image + size > 16777216 goto halt", "if [12013] > 131072 goto halt",
   "if [12014] > 241664 goto halt", "base = 16777216 + 524288", "checked = 0", "budget = 131072",
   "if [12012] != 524288 goto fragments", "budget = 786432", "fragments:",
   "[12100] = 99", "[12101] = 104", "[12102] = 101", "[12103] = 99", "[12104] = 107",
   "[12105] = 101", "[12106] = 100", "[12107] = 32", "[12108] = 32", "[12109] = 98",
   "[12110] = 121", "[12111] = 32"]

private def nextJobRows : List (List Char) :=
  literalRows ["next_job:", "[12006] = 1", "if job == end goto finish", "kind = [job]", "[12007] = kind",
   "if kind < 3 goto halt", "if kind > 5 goto halt", "names = job + 1", "p = names", "count = 0",
   "name:", "start = p", "count = count + 1", "if checked + count > [12004] goto halt", "letter:",
   "if p >= end goto halt", "if p > names + budget goto halt", "ch = [p]",
   "if ch == 0 goto name_end", "if ch == 10 goto name_end", "if ch == 95 goto advance",
   "if ch < 48 goto halt", "if ch <= 57 goto advance", "if ch < 65 goto halt",
   "if ch <= 90 goto advance", "if ch < 97 goto halt", "if ch > 122 goto halt", "advance:",
   "p = p + 1", "goto letter", "name_end:", "if p == start goto halt", "p = p + 1",
   "if ch == 0 goto payload", "if kind != 3 goto halt", "goto name"]

private def copyTextRows : List (List Char) :=
  literalRows ["payload:", "text = p", "[9999] = 1", "dst = base", "n = budget", "if kind == 3 goto copy_text",
   "n = 131072", "if kind == 5 goto affine_input", "n = 262144", "goto copy_text", "affine_input:",
   "[dst] = size", "dst = dst + 1", "p = image", "copy_image:",
   "if p == image + size goto copy_text", "[dst] = [p]", "dst = dst + 1", "p = p + 1",
   "goto copy_image", "copy_text:", "stop = text", "character:", "if stop >= end goto halt",
   "if stop > text + n goto halt", "ch = [stop]", "if ch > 127 goto halt", "[dst] = ch",
   "if ch == 0 goto parse", "dst = dst + 1", "stop = stop + 1", "goto character", "parse:",
   "if stop == text goto halt", "job = stop + 1", "if kind != 3 goto invoke",
   "if job != end goto halt", "[dst + 1] = size", "p = 0", "term_image:",
   "if p == size goto source_header", "[dst + 2 + p] = [image + p]", "p = p + 1", "goto term_image",
   "source_header:", "dst = dst + 2 + size", "[dst] = [12013]", "p = 0", "term_source:",
   "if p == [12013] goto payload_header", "[dst + 1 + p] = [800000 + p]", "p = p + 1",
   "goto term_source", "payload_header:", "dst = dst + 1 + p", "[dst] = [12014]", "p = 0",
   "term_payload:", "if p == [12014] goto invoke", "[dst + 1 + p] = [3705120 + p]", "p = p + 1",
   "goto term_payload"]

private def invokeRows : List (List Char) :=
  literalRows ["invoke:", "parser = 4 + kind + kind", "[base - 4] = [12012]", "[base - 1] = 0",
   "[9999] = parser", "words = [base - 1]", "if words == 0 goto parse_error", "[12006] = 3",
   "src = base + 524288", "if [base - 2] != 0 goto parse_error", "if kind == 3 goto term_frame",
   "if kind == 5 goto affine_frame", "if words < 8 goto halt", "if words > 1024578 goto halt",
   "n = [src]", "if n == 0 goto halt", "if n > 8192 goto halt", "goal = [src + 1]",
   "if goal < 524290 + n + n + n goto halt", "if goal > 524288 + words - 3 goto halt", "goto stage"]

private def termFrameRows : List (List Char) :=
  literalRows ["term_frame:", "if [base - 3] != count goto halt", "if words < 3 goto halt",
   "if words > 1048577 goto halt", "n = [src]", "if n > 524288 goto halt", "if n > budget goto halt",
   "if n + n + 1 != words goto halt", "p = src + 1", "n = 0", "action:", "if [p] > 8 goto halt",
   "if [p] < 7 goto operand", "n = n + 1", "operand:", "p = p + 2", "if p < src + words goto action",
   "if n != count goto halt", "[12016] = [base - 5]", "goto stage"]

private def affineFrameRows : List (List Char) :=
  literalRows ["affine_frame:", "src = base + 1572864", "if words < 3 goto halt",
   "if words > 3 + size + stop - text + stop - text goto halt", "n = [src]", "if n == 0 goto halt",
   "if n > 131072 goto halt", "n = n + n", "if n + n != size goto halt", "n = [src + 1]",
   "if n == 0 goto halt", "if n > stop - text goto halt", "if words != 3 + size + n + n goto halt",
   "if [src + 2] > 26 goto halt", "p = 0", "compare:", "if [src + 3 + p] != [image + p] goto halt",
   "p = p + 1", "if p < size goto compare", "index = 12020 + [src + 2]", "[index] = 1",
   "p = image + 1", "written:", "if [p] == [src + 2] goto assigned", "p = p + 4",
   "if p < image + size goto written", "goto stage", "assigned:", "[index] = 2"]

private def stageRows : List (List Char) :=
  literalRows ["stage:", "p = 0", "save:", "[4000000 + p] = [src + p]", "p = p + 1", "if p < words goto save",
   "[9999] = 1", "p = 0", "restore:", "[base + p] = [4000000 + p]", "p = p + 1",
   "if p < words goto restore", "[base - 4] = [12012]", "[base - 2] = 0", "[base - 1] = 0",
   "[9999] = parser + 1", "if [base - 1] != 1 goto check_error", "if kind != 3 goto accepted",
   "if [base - 2] != count goto halt", "accepted:", "checked = checked + count", "[12006] = 0",
   "if [79] == 1 goto next_job"]

private def reportRows : List (List Char) :=
  literalRows ["if kind == 3 goto term_suffix", "if kind == 4 goto logic_suffix",
    "[12112] = 97", "[12113] = 102", "[12114] = 102", "[12115] = 105", "[12116] = 110",
    "[12117] = 101", "[12118] = 10", "goto report", "logic_suffix:", "[12112] = 108",
    "[12113] = 111", "[12114] = 103", "[12115] = 105", "[12116] = 99", "[12117] = 10",
    "goto report", "term_suffix:", "[12112] = 116", "[12113] = 101", "[12114] = 114",
    "[12115] = 109", "[12116] = 10", "goto report", "parse_error:", "[12006] = 2",
    "[12008] = [base - 2]", "[12009] = 1", "if kind != 3 goto report", "[12009] = [base - 3]",
    "goto report", "check_error:", "[12006] = 4", "[12009] = 1", "if kind != 3 goto report",
    "[12009] = [base - 2]", "report:", "p = names", "index = 0", "report_name:",
    "index = index + 1", "start = p", "scan:", "if [p] == 0 goto found", "if [p] == 10 goto found",
    "p = p + 1", "goto scan", "found:", "if [12006] == 0 goto print",
    "if index != [12009] goto next_name", "[12010] = start", "[12011] = p - start", "goto halt",
    "print:", "[9996] = 12100", "[9997] = 8", "[9999] = 2", "[9996] = start", "[9997] = p - start",
    "[9999] = 2", "[9996] = 12108", "[9997] = kind + 6", "[9999] = 2", "next_name:", "p = p + 1",
    "if p < text goto report_name", "if [12006] != 0 goto halt", "goto next_job"]

private def finishRows : List (List Char) :=
  literalRows ["finish:", "if checked != [12004] goto halt", "[12007] = 0", "[12006] = 0", "[12005] = 1",
   "halt:"]

private def callRows : List (List Char) :=
  literalRows ["[12012] = 524288", "if kind != 5 goto setup", "budget = 131072", "bound = 793216",
    "[12012] = 131072", "setup:", "split:", "n = p - 1", "[12013] = n", "p = p + 1",
    "[12000] = 1000000", "q = 1000000", "save_job:", "if p == w goto assembled",
    "if [serial + p] > 127 goto halt", "[q] = [serial + p]", "p = p + 1", "q = q + 1",
    "goto save_job", "assembled:", "[12001] = q", "verify:", "[12002] = 2100000", "[12003] = [76]",
    "[9999] = 21", "if [12005] == 1 goto success"]

set_option maxRecDepth 20000 in
theorem driver_blocks :
    (LinuxPort.lines driver.text 1 357).filter (fun row => !row.isEmpty) =
      (setupRows ++ nextJobRows ++ copyTextRows ++ invokeRows ++ termFrameRows ++
        affineFrameRows ++ stageRows ++ reportRows ++ finishRows) := by
  unfold LinuxPort.lines driver
  rw [String.toList_ofList]
  apply beq_iff_eq.mp
  decide +kernel

set_option maxRecDepth 30000 in
theorem caller_block :
    let lines := LinuxPort.lines caller.text 1 488
    (lines.drop 31).take 6 ++ (lines.drop 268).take 15 ++ lines.drop 483 = callRows := by
  unfold LinuxPort.lines caller
  rw [String.toList_ofList]
  apply beq_iff_eq.mp
  decide +kernel

end FormLang.Stage2.ProofDriver
