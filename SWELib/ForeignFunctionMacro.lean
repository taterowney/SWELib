import Lean
open Lean

macro "foreign_def " name:ident " : " type:term " := " impl:term : command => do
  let baseName         := name.getId
  let implName         := mkIdent (baseName ++ `Impl)
  let implCorrectDecl  := mkIdent (baseName ++ `ImplCorrect)
  let implCorrectTerm  := mkIdent (baseName ++ `ImplCorrect)
  let csimpName        := mkIdent (baseName ++ `_csimp)
  `(unsafe def $implName : $type := $impl
    opaque $name : $type := default
    unsafe axiom $implCorrectDecl : $name = $implName
    @[csimp] unsafe def $csimpName : $name = $implName := $implCorrectTerm)

/- Decompose syntax tree: e.g. turns A → B → C → D into ([A, B, C], D) -/
partial def decompose : TSyntax `term → MacroM (Array (TSyntax `term) × TSyntax `term)
  | `($dom → $cod) => do
      let (rest, ret) ← decompose cod
      pure (#[dom] ++ rest, ret)
  | ty => pure (#[], ty)

macro "foreign_python_def " name:ident " : " type:term " := " pyName:str : command => do

  /- retType isn't needed due to lean type inference (argTypes isn't either besides needing the size) -/
  let (argTypes, _retType) ← decompose type

  /- count number of args and create the syntax (a0, a1, ...) for each and bundles into array ([a0, a1, ...]) -/
  let n := argTypes.size
  let argIdents : Array (TSyntax `term) :=
    ((List.range n).map (fun i => mkIdent (Name.mkSimple s!"a{i}"))).toArray

  /- Builds the JSON array -/
  let jsonArgs ← argIdents.mapM (fun a => `(Lean.toJson $a))
  let jsonArr ← `(Lean.Json.arr #[$jsonArgs,*])

  /- The desired function body -/
  let body ← `(
    match unsafeIO (callPython $pyName $jsonArr) with
    | .error e => panic! s!"IO error: {toString e}"
    | .ok json =>
      match Lean.fromJson? json with
      | .ok v    => v
      | .error e => panic! s!"decode error: {e}")

  /- Create pure stand-in -/
  let lambda ← argIdents.foldrM (fun a acc => `(fun $a => $acc)) body
  `(foreign_def $name : $type := $lambda)
