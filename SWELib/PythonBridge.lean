import Lean

open Lean

def processFlags : IO.Process.StdioConfig := { stdin := .piped, stdout := .piped, stderr := .piped }

initialize DispatcherProc : IO.Ref (Option (IO.Process.Child processFlags)) ← IO.mkRef none

def spawnDispatcher : IO (IO.Process.Child processFlags) := do
  let p ← IO.Process.spawn {
    processFlags with
      cmd  := "python3"
      args := #["scripts/ffm_python_side/dispatcher.py"]
  }
  DispatcherProc.set (some p)
  pure p

def callPython (name : String) (args : Lean.Json) : IO Lean.Json := do
  /- Set `DispatcherProc` to `dispatcher.py` if it isn't set already, or has exited -/
  let proc ← match ← DispatcherProc.get with
  | none   => spawnDispatcher
  | some p =>
    match ← p.tryWait with
    | none   => pure p          -- (this means it's still alive)
    | some _ => spawnDispatcher -- (exited/crashed)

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
