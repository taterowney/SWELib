import Lean
import SWELib.PythonBridge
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

/- USAGE:
   foreign_python_def pyAdd : Nat → Nat → Nat := "add"
   pre  := ...
   pre  := ...
   post := ...
   post := ... (each "..." is a Prop; pre/post may each appear zero or more times.
                 An axiom `pyAdd_spec` is only generated if at least one post is given.) -/
macro "foreign_python_def " name:ident " : " type:term " := " pyName:str pre:(" pre " term)* post:(" post " term)* : command => do

  /- retType isn't needed due to lean type inference (argTypes isn't either besides needing the size) -/
  let (argTypes, _retType) ← decompose type

  /- count number of args and create the syntax (a0, a1, ...) for each and bundles into array ([a0, a1, ...]) -/
  let n := argTypes.size
  let argIdents : Array (TSyntax `ident) :=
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

  /- unwrap the raw ("pre"/"post" term) group matches down to just the term -/
  let preTerms : Array (TSyntax `term) := pre.map (fun stx => ⟨stx.raw[1]!⟩)
  let postTerms : Array (TSyntax `term) := post.map (fun stx => ⟨stx.raw[1]!⟩)

  /- no posts supplied -> nothing worth stating, just emit the definition -/
  if postTerms.isEmpty then
    `(foreign_def $name : $type := $lambda)
  else do
    let specName := mkIdent (Name.mkSimple s!"{name.getId}_spec")

    /- applies a predicate term to the generated args: p a0 a1 -/
    let applyArgs (p : TSyntax `term) : MacroM (TSyntax `term) :=
      argIdents.foldlM (fun acc a => `($acc $a)) p

    /- [p1, p2, p3] -> p1 ∧ p2 ∧ p3 -/
    let conjoin (ps : Array (TSyntax `term)) : MacroM (TSyntax `term) := do
      match ps.toList with
      | []      => `(True)
      | p :: ps => ps.foldlM (fun acc p => `($acc ∧ $p)) p

    /- pyAdd a0 a1 -/
    let call ← applyArgs name

    /- post1 a0 a1 (pyAdd a0 a1) ∧ post2 a0 a1 (pyAdd a0 a1) ∧ ... -/
    let postApps ← postTerms.mapM (fun p => do
      let applied ← applyArgs p
      `($applied $call))
    let postConj ← conjoin postApps

    /- pre1 a0 a1 ∧ pre2 a0 a1 ∧ ... , or nothing if pre was never given -/
    let preApps ← preTerms.mapM applyArgs

    let bodyProp ←
      if preApps.isEmpty then
        pure postConj
      else do
        let preConj ← conjoin preApps
        `($preConj → $postConj)

    let stmt ← argIdents.foldrM (fun a acc => `(∀ $a, $acc)) bodyProp

    `(foreign_def $name : $type := $lambda
      axiom $specName : $stmt)
