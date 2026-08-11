import Lean
import SWELib.ForeignFunctionMacro

open Lean

def processFlags : IO.Process.StdioConfig := { stdin := .piped, stdout := .piped, stderr := .piped }

initialize DispatcherProc : IO.Ref (Option (IO.Process.Child processFlags)) ← IO.mkRef none

def callPython (name : String) (args : Lean.Json) : IO Lean.Json := do
  /- Set `DispatcherProc` to `dispatcher.py` if it isn't set already -/
  let proc ← match ← DispatcherProc.get with
    | some p => pure p
    | none   =>
      let p ← IO.Process.spawn {
        processFlags with
          cmd  := "python3"
          args := #["scripts/ffm_python_side/dispatcher.py"]
      }
      DispatcherProc.set (some p)
      pure p

  /- Writing the request (one newline at the end, so each req corresponds to ONE line.
     This is necessary since we read one line on the other end) -/
  let msg := Lean.Json.mkObj [
    ("function", Lean.Json.str name),
    ("args", args)
  ]
  proc.stdin.putStrLn msg.compress
  proc.stdin.flush

  /- Reading the response, same as receiveRequestsImpl -/
  let mut raw := ""
  while raw.isEmpty do
    raw ← proc.stdout.getLine
  let j ← match Lean.Json.parse raw with
    | .ok p    => pure p
    | .error e => throw (IO.userError s!"JSON parse error: {e}")

  /- Extract the `result` field of the response JSON -/
  match j.getObjVal? "result" with
  | .ok result => pure result
  | .error _   => throw (IO.userError s!"callPython failed: {j.compress}")

unsafe def addImpl (a b : Nat) : Nat :=
  match unsafeIO (callPython "add" (Lean.Json.arr #[Lean.toJson a, Lean.toJson b])) with
  | .error e => panic! s!"IO error: {toString e}"
  | .ok json =>
    match Lean.fromJson? json with
    | .ok n    => n
    | .error e => panic! s!"decode error: {e}"

foreign_def pyAdd : Nat → Nat → Nat := addImpl

def main : IO Unit := do
  let result ← callPython "add" (Lean.Json.arr #[Lean.toJson (3 : Nat), Lean.toJson (4 : Nat)])
  IO.println s!"raw result = {result.compress}"
  IO.println s!"pyAdd 3 4 = {pyAdd 3 4}"
