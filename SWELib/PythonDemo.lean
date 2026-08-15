import Lean
import SWELib.ForeignFunctionMacro
import SWELib.PythonBridge

open Lean

foreign_python_def pyAdd : Nat → Nat → Nat := "add"
  post fun a b r => r = a + b

example : pyAdd 2 3 = 2 + 3 := pyAdd_spec 2 3

def main : IO Unit := do
  let result ← callPython "add" (Lean.Json.arr #[Lean.toJson (3 : Nat), Lean.toJson (4 : Nat)])
  IO.println s!"raw result = {result.compress}"
  IO.println s!"pyAdd 3 4 = {pyAdd 3 4}"
