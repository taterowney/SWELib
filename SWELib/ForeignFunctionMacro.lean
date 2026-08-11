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
