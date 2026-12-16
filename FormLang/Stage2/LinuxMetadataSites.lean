import FormLang.Stage2.LinuxFileWrite

/-! The remaining command-4 sites in `bootstrap/files.form`. Like
`LinuxFile.writes`, these are source-level straight-line stores. A call
starts after the selected stores have reached their slots, with the last
value in RDX. This does not execute the source interpreter, CALL or RET.
In particular, `parent` and `fd` denote the caller's saved registers.
The publication script below will select them from the *returned* slots. -/
namespace FormLang.Stage2.LinuxMetadata
open LinuxPort
open HostFile (Mode)

/-- Numeric write modes. The input sites use `follow = true` for mode 1. -/
def number : Mode → Nat
  | .regular => 3
  | .executable => 4
  | .exclusive => 5

def atCwd : Nat := 2^64 - 100

inductive Site where
  | openRead (follow : Bool)
  | directory
  | random
  | create (parent : Nat)
  | chmod (fd : Nat) (mode : Mode)
  | sync (fd : Nat)
  | descriptor (fd : Nat)
  | input (follow : Bool)
  | target (parent : Nat)
  | sibling (parent : Nat)
  | rename (parent : Nat) (mode : Mode)
  | unlink (parent : Nat)
  | release (parent : Nat)

inductive Arg where
  | lit (n : Nat)
  | parent (n : Nat)
  | fd (n : Nat)

def Arg.eval : Arg → Nat
  | .lit n | .parent n | .fd n => n

def Arg.text : Arg → List Char
  | .lit n => Nat.toDigits 10 n
  | .parent _ => "parent".toList
  | .fd _ => "fd".toList

abbrev Stores := List (Nat × Arg)

def text (xs : Stores) : List (List Char) :=
  xs.map fun (i, a) => '[' :: Nat.toDigits 10 i ++ "] = ".toList ++ a.text

private def dispatch : Stores := [(9999, .lit 4)]
private def openRead : Stores :=
  [(9980, .lit 257), (9981, .parent atCwd), (9982, .lit 268843456), (9983, .lit 526592)]
private def noFollow : Stores := [(9983, .lit 657664)]
private def openDir : Stores :=
  [(9980, .lit 257), (9981, .parent atCwd), (9982, .lit 268843456), (9983, .lit 589824)]
private def random : Stores :=
  [(9980, .lit 318), (9981, .lit 268875456), (9982, .lit 16), (9983, .lit 0)]
private def create (p : Nat) : Stores :=
  [(9980, .lit 257), (9981, .parent p), (9982, .lit 268859456), (9983, .lit 524482),
   (9984, .lit 384)]
private def chmod (fd : Nat) : Stores := [(9980, .lit 91), (9981, .fd fd), (9982, .lit 384)]
private def executable : Stores := [(9982, .lit 448)]
private def exclusive : Stores := [(9982, .lit 420)]
private def sync (fd : Nat) : Stores := [(9980, .lit 74), (9981, .fd fd)]
private def descriptor (fd : Nat) : Stores :=
  [(9980, .lit 5), (9981, .fd fd), (9982, .lit 268867456)]
private def input : Stores := [(9982, .lit 268843456)]
private def target : Stores := [(9982, .lit 268851456)]
private def sibling : Stores := [(9982, .lit 268859456)]
private def entry (p : Nat) : Stores :=
  [(9980, .lit 262), (9981, .parent p), (9983, .lit 268867456), (9984, .lit 256)]
private def followLink : Stores := [(9984, .lit 0)]
private def rename : Stores := [(9980, .lit 264)]
private def noReplace : Stores := [(9980, .lit 316), (9985, .lit 1)]
private def commit (p : Nat) : Stores :=
  [(9981, .parent p), (9982, .lit 268859456), (9983, .parent p), (9984, .lit 268851456)]
private def unlink (p : Nat) : Stores :=
  [(9980, .lit 263), (9981, .parent p), (9982, .lit 268859456), (9983, .lit 0)]
private def release (p : Nat) : Stores := [(9980, .lit 3), (9981, .parent p)]

/-- Keep overwritten assignments and their order. In particular renameat
leaves the optional fifth argument untouched, unlike renameat2. -/
def writes (s : Site) : Stores :=
  (match s with
  | .openRead follow => openRead ++ (if follow then [] else noFollow)
  | .directory => openDir
  | .random => random
  | .create p => create p
  | .chmod fd m => chmod fd ++ (if number m = 3 then [] else
      executable ++ (if number m = 4 then [] else exclusive))
  | .sync fd => sync fd
  | .descriptor fd => descriptor fd
  | .input follow => input ++ entry atCwd ++ (if follow then followLink else [])
  | .target p => target ++ entry p
  | .sibling p => sibling ++ entry p
  | .rename p m => rename ++ (if number m ≠ 5 then [] else noReplace) ++ commit p
  | .unlink p => unlink p
  | .release p => release p) ++ dispatch

/-- Exact Linux x86-64 argument order, including the dirty trailing slots.
`addr` uses the actual host word base, so this also checks each decimal
byte pointer in the store lists against the intended word index. -/
def call (m : Nat → Nat) : Site → Call
  | .openRead follow => ⟨257, atCwd, addr 51000, if follow then 526592 else 657664,
      m 9984, m 9985, m 9986⟩
  | .directory => ⟨257, atCwd, addr 51000, 589824, m 9984, m 9985, m 9986⟩
  | .random => ⟨318, addr 55000, 16, 0, m 9984, m 9985, m 9986⟩
  | .create p => ⟨257, p, addr 53000, 524482, 384, m 9985, m 9986⟩
  | .chmod fd mode => ⟨91, fd, mode.expected - 32768, m 9983, m 9984, m 9985, m 9986⟩
  | .sync fd => ⟨74, fd, m 9982, m 9983, m 9984, m 9985, m 9986⟩
  | .descriptor fd => ⟨5, fd, addr 54000, m 9983, m 9984, m 9985, m 9986⟩
  | .input follow => ⟨262, atCwd, addr 51000, addr 54000, if follow then 0 else 256,
      m 9985, m 9986⟩
  | .target p => ⟨262, p, addr 52000, addr 54000, 256, m 9985, m 9986⟩
  | .sibling p => ⟨262, p, addr 53000, addr 54000, 256, m 9985, m 9986⟩
  | .rename p mode => if mode = .exclusive then
      ⟨316, p, addr 53000, p, addr 52000, 1, m 9986⟩
    else ⟨264, p, addr 53000, p, addr 52000, m 9985, m 9986⟩
  | .unlink p => ⟨263, p, addr 53000, 0, m 9984, m 9985, m 9986⟩
  | .release p => ⟨3, p, m 9982, m 9983, m 9984, m 9985, m 9986⟩

open Backend.X64

private def install (atSlot : Nat → Nat) (ws : Stores) (mem : Nat → Nat) :=
  ws.foldl (fun m j => X86.upd m (atSlot j.1) j.2.eval) mem

def prepare (f : Nat) (x : XSt) (s : Site) : XSt :=
  let mem := install (slot f) (writes s) x.m.mem
  let y := { x with m := { x.m with mem } }
  y.set 2 (word f y 9999)

private theorem within (s : Site) : ∀ j ∈ writes s, 9980 ≤ j.1 ∧ j.1 ≤ 9999 := by
  have valid : (writes s).all (fun j => decide (9980 ≤ j.1 ∧ j.1 ≤ 9999)) = true := by
    cases s <;> (try cases ‹Mode›) <;> (try cases ‹Bool›) <;> rfl
  simpa only [List.all_eq_true, decide_eq_true_eq] using valid

private theorem simulate (f m) (ws : Stores)
    (h : ∀ j ∈ ws, 9980 ≤ j.1 ∧ j.1 ≤ 9999) :
    ∀ i, 9980 ≤ i ∧ i ≤ 9999 →
      install (slot f) ws m (slot f i) = install id ws (m ∘ slot f) i := by
  suffices ∀ (a b : Nat → Nat), (∀ i, 9980 ≤ i ∧ i ≤ 9999 → a (slot f i) = b i) →
      ∀ i, 9980 ≤ i ∧ i ≤ 9999 → install (slot f) ws a (slot f i) = install id ws b i from
    this _ _ (fun _ _ => rfl)
  induction ws with
  | nil => exact fun _ _ eq => eq
  | cons j js ih =>
    rw [List.forall_mem_cons] at h
    intro a b eq
    apply ih h.2
    intro i ok
    have inj : slot f i = slot f j.1 ↔ i = j.1 := by unfold slot addr; omega
    change X86.upd a (slot f j.1) j.2.eval (slot f i) = X86.upd b j.1 j.2.eval i
    simp only [X86.upd, inj, eq i ok]

private theorem symbolic (s : Site) (m : Nat → Nat) :
    let y := install id (writes s) m
    y 9999 = 4 ∧ Call.mk (y 9980) (y 9981) (y 9982) (y 9983) (y 9984) (y 9985) (y 9986) = call m s := by
  cases s <;> (try cases ‹Mode›) <;> (try cases ‹Bool›) <;>
    simp [install, writes, dispatch, openRead, noFollow, openDir, random, create,
      chmod, executable, exclusive, sync, descriptor, input, target, sibling, entry, followLink,
      rename, noReplace, commit, unlink, release, number, Mode.expected, Arg.eval, call,
      X86.upd, addr]

theorem prepare_exact (f x s) :
    let y := prepare f x s
    y.r 2 = 4 ∧ word f y 9999 = 4 ∧ request f y = call (word f x) s := by
  have slots (i) (ok : 9980 ≤ i ∧ i ≤ 9999) :
      word f (prepare f x s) i = install id (writes s) (word f x) i :=
    simulate f x.m.mem _ (within s) i ok
  have cmd := (slots 9999 (by decide)).trans (symbolic s (word f x)).1
  refine ⟨?_, cmd, ?_⟩
  · rw [prepare, set_r, ite_eq_left rfl]; exact cmd
  · simp only [request, slots 9980 (by decide),
      slots 9981 (by decide), slots 9982 (by decide), slots 9983 (by decide),
      slots 9984 (by decide), slots 9985 (by decide), slots 9986 (by decide)]
    exact (symbolic s (word f x)).2

theorem prepare_frame {f a} (other : LinuxFile.Outside f a) (x s) :
    (prepare f x s).m.mem a = x.m.mem a := by
  suffices ∀ (ws : Stores) (m : Nat → Nat), (∀ j ∈ ws, 9980 ≤ j.1 ∧ j.1 ≤ 9999) →
      ws.foldl (fun mem j => X86.upd mem (slot f j.1) j.2.eval) m a = m a from
    this _ _ (within s)
  intro ws
  induction ws with
  | nil => intros; rfl
  | cons j js ih =>
    intro m h
    rw [List.forall_mem_cons] at h
    rw [List.foldl_cons, ih _ h.2, X86.upd, ite_eq_right (other _ h.1.1 h.1.2)]

-- Elaborate expected rows as character lists, avoiding a second kernel
-- UTF-8 traversal over literal strings. The LHS is still `LinuxFile.source`.
open Lean in
local macro "literalRows" "[" ss:str,* "]" : term => do
  return quote (ss.getElems.toList.map (fun s => s.getString.toList))

private def paths : List (List Char) :=
  literalRows ["pack_name:", "[9995] = 52000", "[9996] = name", "[9997] = p - name + 1",
    "[9998] = 1", "[9999] = 5", "p = 60000 + name - path", "if p != 60000 goto parent_path",
    "[p] = 46", "p = p + 1", "parent_path:", "[p] = 0", "path = 60000", "pack_path:",
    "[9995] = 51000", "[9996] = path", "[9997] = p - path + 1", "[9998] = 1", "[9999] = 5",
    "", "", "parent = 18446744073709551516", "if mode > 2 goto measure", "[50007] = 4",
    "state = 1"] ++ text input ++ literalRows ["goto entry_stat", "", "", "", "input_entry:",
    "dev = [54000]", "ino = [54001]", "[50007] = 5", "if [54006] > size goto halt", "size = [54006]"]

private def opens : List (List Char) :=
  text openRead ++ literalRows ["if mode == 1 goto open_read"] ++ text noFollow ++
  literalRows ["open_read:"] ++ text dispatch ++ literalRows ["fd = [9987]", "if fd > 2147483647 goto halt",
    "state = 2", "goto descriptor_stat", "input_fd:", "if [54000] != dev goto read_error",
    "if [54001] != ino goto read_error", "[50007] = 5", "if [54006] != size goto read_error"]

private def setup : List (List Char) :=
  literalRows ["directory:", "[50007] = 6"] ++ text (writes .directory) ++
  literalRows ["parent = [9987]", "if parent > 2147483647 goto halt", "prior = 0", "state = 3"] ++
  text target ++ literalRows ["goto entry_stat", "old_entry:", "if mode == 5 goto close_parent",
    "prior = 1", "dev = [54000]", "ino = [54001]", "", "", "", "stage_name:", "[50007] = 7"] ++
  text (writes .random) ++ literalRows ["if [9987] != 16 goto close_parent", "[9995] = 55100",
    "[9996] = 55000", "[9997] = 16", "[9998] = 1", "[9999] = 6"]

private def opening : List (List Char) :=
  literalRows ["[56000] = 46", "[56001] = 97", "[56002] = 114", "[56003] = 116", "[56004] = 105",
    "[56005] = 102", "[56006] = 97", "[56007] = 99", "[56008] = 116", "[56009] = 45",
    "p = 55100", "q = 56010", "hex:", "ch = [p]", "left = 0", "quotient:", "if ch < 16 goto digits",
    "ch = ch - 16", "left = left + 1", "goto quotient", "digits:", "if left < 10 goto high",
    "left = left + 39", "high:", "if ch < 10 goto low", "ch = ch + 39", "low:", "[q] = left + 48",
    "[q + 1] = ch + 48", "p = p + 1", "q = q + 2", "if p < 55116 goto hex",
    "[q] = 0", "p = 56000", "if [name] != 46 goto pack_stage", "p = p + 1", "pack_stage:",
    "[9995] = 53000", "[9996] = p", "[9997] = q - p + 1", "[9998] = 1", "[9999] = 5", "", "", ""] ++
  text (writes (.create 0)) ++ literalRows ["fd = [9987]", "if fd > 2147483647 goto close_parent",
    "created = 0", "state = 4", "goto descriptor_stat", "stage_fd:", "created = 1",
    "stageDev = [54000]", "stageIno = [54001]", "[50007] = 8"]

private def afterWrite : List (List Char) :=
  text (chmod 0) ++ literalRows ["if mode == 3 goto chmod"] ++ text executable ++
  literalRows ["if mode == 4 goto chmod"] ++ text exclusive ++ literalRows ["chmod:"] ++ text dispatch ++
  literalRows ["if [9987] != 0 goto abort_stage"] ++ text (writes (.sync 0)) ++
  literalRows ["if [9987] != 0 goto abort_stage", "[50007] = 9", "state = 5", "goto descriptor_stat",
    "", "", "", "readback:", "if [54000] != stageDev goto abort_stage",
    "if [54001] != stageIno goto abort_stage", "if [54006] != size goto abort_stage",
    "q = 33152", "if mode == 3 goto permissions", "q = 33216", "if mode == 4 goto permissions",
    "q = 33188", "permissions:", "if [55000] != q goto abort_stage"]

private def afterClose : List (List Char) :=
  literalRows ["[50007] = 10", "state = 6", "goto inspect_stage", "stage_entry:",
    "if [54000] != stageDev goto close_parent", "if [54001] != stageIno goto close_parent",
    "if state == 8 goto unlink", "state = 7"] ++ text target ++ literalRows ["goto entry_stat", "recheck:",
    "if prior == 0 goto cleanup", "if [54000] != dev goto cleanup", "if [54001] != ino goto cleanup",
    "", "", "", "rename:", "[50007] = 11"] ++ text rename ++ literalRows ["if mode != 5 goto commit"] ++
  text noReplace ++ literalRows ["commit:"] ++ text (commit 0) ++ text dispatch ++
  literalRows ["if [9987] != 0 goto cleanup", "success:", "[50006] = size", "[50007] = 0", "[50005] = 1",
    "if mode <= 2 goto halt", "goto close_parent", "", "", "", "abort_stage:"] ++
  LinuxFile.text .close ++ literalRows ["cleanup:", "if created == 0 goto unlink", "state = 8",
    "goto inspect_stage", "unlink:"] ++ text (writes (.unlink 0)) ++ literalRows ["close_parent:"] ++
  text (writes (.release 0)) ++ literalRows ["goto halt"]

private def sharedStat : List (List Char) :=
  literalRows ["descriptor_stat:"] ++ text (descriptor 0) ++ literalRows ["goto stat_call", "inspect_stage:"] ++
  text sibling ++ literalRows ["entry_stat:"] ++ text (entry 0) ++ literalRows ["if mode != 1 goto stat_call"] ++
  text followLink ++ literalRows ["stat_call:"] ++ text dispatch ++ literalRows ["if [9987] == 0 goto regular",
    "if [9987] != 18446744073709551614 goto stat_error", "if state != 1 goto absent",
    "[50008] = 1", "goto halt", "absent:", "if state == 3 goto stage_name",
    "if state != 7 goto stat_error", "if prior == 0 goto rename", "goto cleanup", "regular:",
    "[9995] = 55000", "[9996] = 54003", "[9997] = 1", "[9998] = 4", "[9999] = 6",
    "if [55000] < 32768 goto stat_error", "if [55000] >= 36864 goto stat_error",
    "if state == 1 goto input_entry", "if state == 2 goto input_fd", "if state == 3 goto old_entry",
    "if state == 4 goto stage_fd", "if state == 5 goto readback", "if state == 7 goto recheck",
    "goto stage_entry", "stat_error:", "if state == 1 goto halt", "if state == 2 goto read_error",
    "if state == 3 goto close_parent", "if state <= 5 goto abort_stage", "if state <= 7 goto cleanup",
    "goto close_parent", "halt:"]

-- Finite syntax checks only. `LinuxFile.site_source` covers the transfers
-- and closes interleaved with these regions. Argument spelling does not
-- depend on the number passed for the caller's parent and fd registers.
set_option maxRecDepth 20000 in
theorem site_source :
    let r := lines LinuxFile.source 61 (460 - 61 + 1)
    r.take (96 - 61 + 1) = paths ∧
    (r.drop (134 - 61)).take 17 = opens ∧
    (r.drop (201 - 61)).take 95 = setup ++ opening ∧
    (r.drop (303 - 61)).take 31 = afterWrite ∧
    (r.drop (350 - 61)).take 58 = afterClose ∧
    r.drop (412 - 61) = sharedStat := by
  unfold lines LinuxFile.source
  rw [String.toList_ofList]
  decide +kernel

/-- These bytes from the checked decimal stores are SYSCALL, the sole
result store and RET. `LinuxPort.image_decodes` also covers the dispatch
and all argument loads used by `LinuxPort.Steps`. -/
theorem port_bytes :
    (bytes systemWords).drop (0x2e9 - 89 * 8) = [0x0f, 0x05, 0x48, 0x89, 0x43, 0x38, 0xc3] ∧
    image = some code := by
  exact ⟨by decide +kernel, image_decodes⟩

end FormLang.Stage2.LinuxMetadata
