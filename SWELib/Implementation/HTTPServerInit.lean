def processFlags : IO.Process.StdioConfig := { stdin := .piped, stdout := .piped, stderr := .piped }

initialize HTTPServerProc : IO.Ref (Option (IO.Process.Child processFlags)) ← IO.mkRef none
