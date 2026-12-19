import FormLang.Machine.ExecData
import FormLang.Machine.ExecFile
import FormLang.Machine.ExecSource
import FormLang.Machine.RowOrigin
import FormLang.Machine.TextCover
import FormLang.Machine.Edges
import FormLang.Machine.SlotFit
import FormLang.Machine.Relocate
import FormLang.Machine.OnlyFault

/-! Standalone ET_EXEC system modules. Unlike the bare image, a program can
    interleave handwritten assembly and generated functions, even across
    compilation units. Symbols are untrusted placement hints. Verify the
    actual executable bytes at the hinted addresses; allow a gap ONLY where
    an explicit machine block occurs, not at every procedure boundary. -/
namespace FormLang.Machine.ExecLink
open Proc ExecSource

abbrev Sources := List (List String × String)

def sources (dir : System.FilePath) (roots : List String) : IO Sources := do
  roots.mapM fun name => do
    let root :: deps := (← KernelSource.closure dir name).reverse
      | throw <| IO.userError s!"missing root: {name}"
    return (deps.reverse,root)

def units (src : Sources) := src.mapM fun x => readWith x.1 x.2

def functions (us : List UnitInfo) := us.flatMap fun u => u.m.functions

def insertions (us : List UnitInfo) : List (Nat × Option String) := Id.run do
  let mut n := 0
  let mut result := []
  for u in us do
    for (j,r) in u.gaps do result := (n+j,r) :: result
    n := n+u.m.functions.length
  return result.reverse

structure Range where
  index : Nat
  lo : Nat
  hi : Nat
  deriving Repr

def Range.contains (r : Range) (p : Nat) : Bool := r.lo ≤ p && p < r.hi

def symbol (name : String) (n : Nat) := s!"fk_{n}_{name}"

def helpers (syms : Names) (us : List UnitInfo) : Except String (List Proc.Symbol) :=
  (us.flatMap UnitInfo.raw).mapM fun (name,n) => do
    let some pc := ExecNames.resolve syms (symbol name n) | throw s!"raw label: {name}"
    return (name,n,pc)

/-- Address-taken machine labels are not user allocations. Each must be
    named explicitly at a boundary; the actual address is checked there. -/
def callbacks (us : List UnitInfo) (syms globals : Names) : Except String Names := do
  let addrs := (functions us).flatMap fun d => d.body.filterMap fun x => match x with
    | .addr _ name => some name
    | _ => none
  (addrs.eraseDups.filter fun name => (globals.lookup name).isNone).mapM fun name => do
    let some a := ExecNames.resolve syms name | throw s!"unbound callback: {name}"
    return (name,a)

structure Plan where
  layout : Layout
  rows : List Pending
  gaps : List Range

def locate (code : Code) (us : List UnitInfo) (syms globals : Names)
    (external : List Proc.Symbol) : Except String Plan := do
  let mut names := external
  let mut labels := []
  let mut bs := []
  let mut pc := code.start
  let mut gaps := []
  let mut n := 0
  for d in functions us do
    let some a := ExecNames.resolve syms d.name | throw s!"undefined procedure: {d.name}"
    if ExecNames.resolve syms (symbol d.name d.arity) != some a then throw s!"bad ABI: {d.name}"
    if a < pc || code.limit ≤ a then throw s!"overlap at {d.name} ({a} vs {pc})"
    if pc < a then gaps := Range.mk n pc a :: gaps
    names := (d.name,d.arity,a) :: names
    let (next,marks,sites) ← Proc.place code d a labels bs
    labels := marks
    bs := sites
    pc := next
    n := n+1
  if pc < code.limit then gaps := Range.mk n pc code.limit :: gaps
  return ⟨⟨names,globals,labels⟩,bs.reverse,gaps.reverse⟩

structure Image where
  modules : List UnitInfo
  symbols : Names
  external : List Proc.Symbol
  globals : Names
  links : Names
  plan : Plan
  sites : List Site

def Image.raw (k : Image) := k.external.map fun (_,n,p) => (p,n)

def Image.ranges (k : Image) := k.plan.gaps.map fun g => (g.lo,g.hi)

/-- A gap must be anchored between the exact adjacent generated rows, not
    merely assigned an arbitrary index at which raw text would be allowed. -/
def span (f : File) (k : Image) (g : Range) : Bool :=
  let n := ((functions k.modules).take g.index).foldl (fun x d => x + (RowOrigin.rows d).length) 0
  let lo := if n = 0 then (ExecFile.code f).start else (k.sites[n-1]?.map Site.fall).getD 0
  let hi := (k.sites[n]?.map Site.pc).getD (ExecFile.code f).limit
  g.lo == lo && g.hi == hi

def machine (f : File) (k : Image) : Bool :=
  let marks := insertions k.modules
  ExecNames.resolve k.symbols "_start" == some (ExecFile.entry f) &&
  k.plan.gaps.any (fun g => g.contains (ExecFile.entry f) && marks.contains (g.index,some "_start")) &&
  k.plan.layout.globals == k.globals ++ k.links &&
  k.links.all (fun (name,p) => ExecNames.resolve k.symbols name == some p &&
    k.plan.gaps.any fun g => g.contains p && marks.contains (g.index,some name)) &&
  k.plan.gaps.all (fun g => span f k g && marks.any (·.1 == g.index)) &&
  k.external.all (fun (n,a,p) => a ≤ 6 && ExecNames.resolve k.symbols (symbol n a) == some p &&
    k.plan.gaps.any fun g =>
    g.contains p && marks.contains (g.index,some (symbol n a)))

def translate (f : File) (k : Image) : Bool :=
  RowOrigin.accept (functions k.modules) k.external k.plan.layout k.plan.rows &&
  machine f k && TextCover.accept (ExecFile.code f) k.sites k.ranges &&
  k.sites.all (·.valid (ExecFile.code f)) &&
  Edges.accept k.sites k.raw && SlotFit.accept k.sites

/-- Anonymous raw-only images are outside the generated-code profile. -/
def check (src : Sources) (f : File) : Except String Image := do
  unless ExecFile.accept f do throw "unsupported load segments"
  let syms ← ExecNames.read f
  let us ← units src
  if (functions us).isEmpty then throw "no generated procedures"
  let raw ← helpers syms us
  let gs ← ExecData.find (ExecFile.ro f) (ExecFile.space f) (us.map UnitInfo.m) syms
  let links ← callbacks us syms gs
  let plan ← locate (ExecFile.code f) us syms (gs ++ links) raw
  let ss ← blocks plan.layout plan.rows
  let k := Image.mk us syms raw gs links plan ss
  unless translate f k do throw "invalid generated code or machine boundaries"
  return k

end FormLang.Machine.ExecLink
