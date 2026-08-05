import Lean
import SWELib.Protocols.HTTP.HTTP
import SWELib.Implementation.HTTPServerInit

namespace HTTP

open Lean Lean.Json

/-- Parse "/addTask" or "/foo/bar?key=val" into a Target.origin.
    Splits on the first "?" for the optional query string, then splits
    the path on "/" and drops empty segments. -/
private def parseTarget (s : String) : Target :=
  let (pathPart, query) :=
    match s.splitOn "?" with
    | p :: rest => (p, if rest.isEmpty then none else some (String.intercalate "?" rest))
    | []        => ("", none)
  let segments := pathPart.splitOn "/" |>.filter (· != "")
  Target.origin segments query

/-- Parse a JSON object of string values into a List Header.
    Any entry whose name is not a valid Token or whose value is not a valid
    FieldValue is silently skipped rather than failing the whole request. -/
private def parseHeaders (j : Json) : List Header :=
  match j.getObj? with
  | .error _ => []
  | .ok kvMap =>
    kvMap.toList.filterMap fun (k, v) =>
      match v.getStr?, Token.mk? k with
      | .ok vStr, some name => FieldValue.mk? vStr |>.map fun value => { name, value }
      | _, _                => none

/-- Serialize a List Header into a JSON object of strings. -/
private def headersToJson (headers : List Header) : Json :=
  Json.mkObj (headers.map fun h => (h.name.val, Json.str h.value.val))

/-- Decode a request emitted by server.py:
      {"method":"POST","target":"/addTask","version":"HTTP/1.1",
       "headers":{"Content-Type":"application/json"},"body":"..."}
    Returns Except String HTTP.Request. -/
instance : FromJson HTTP.Request where
  fromJson? := fun j => do
    let methodStr  ← j.getObjValAs? String "method"
    let targetStr  ← j.getObjValAs? String "target"
    let versionStr ← j.getObjValAs? String "version"
    let headersJ   ← j.getObjVal? "headers"
    let bodyStr    ← j.getObjValAs? String "body"
    let method  ← match Token.mk? methodStr with
      | some t => pure t
      | none   => throw s!"invalid HTTP method token: {methodStr}"
    let version ← match Version.mk? versionStr with
      | some v => pure v
      | none   => throw s!"unsupported HTTP version: {versionStr}"
    pure {
      line    := { method, target := parseTarget targetStr, version }
      headers := parseHeaders headersJ
      body    := bodyStr.toUTF8
    }

/-- Serialize a response into the JSON format server.py expects:
      {"version":"HTTP/1.1","status":200,"reason":"OK","headers":{},"body":""} -/
instance : ToJson HTTP.Response where
  toJson := fun r =>
    Json.mkObj [
      ("version", Json.str r.line.version.val),
      ("status",  Lean.toJson r.line.statusCode.val),
      ("reason",  Json.str r.line.reasonPhrase.val),
      ("headers", headersToJson r.headers),
      ("body",    Json.str ((String.fromUTF8? r.body).getD ""))
    ]

/-- Spawn server.py and stream HTTP requests through it.
    TODO: path is relative to cwd at launch; set an absolute path or an env var
    once the mentor confirms the deployment setup. -/
@[never_extract, noinline]
unsafe def receiveRequestsImpl : RequestStream :=
  { next? := fun _ =>
    let res := unsafeIO do
      let proc ← match ← HTTPServerProc.get with
        | some p => pure p
        | none   =>
          let p ← IO.Process.spawn {
            processFlags with
              cmd  := "python3"
              args := #["scripts/http_tool/server.py", "8000"]
          }
          HTTPServerProc.set (some p)
          pure p
      let mut raw := ""
      while raw.isEmpty do
        raw ← proc.stdout.getLine
      let j   ← match Json.parse raw with
        | .ok p  => pure p
        | .error e => throw (IO.userError s!"JSON parse error: {e}")
      let req ← match (fromJson? j : Except String Request) with
        | .ok r  => pure r
        | .error e => throw (IO.userError s!"Request decode error: {e}")
      pure req
    match res with
    | .ok req => some (req, receiveRequestsImpl)
    | .error e => panic! s!"receiveRequests failed: {e}"
  }

@[never_extract, noinline]
unsafe def sendResponseImpl (res : HTTP.Response) : Bool :=
  let result := unsafeIO do
    match ← HTTPServerProc.get with
    | some p =>
      p.stdin.putStrLn (toJson res).compress
      p.stdin.flush
    | none   =>
      throw (IO.userError "no server process to send response to")
  match result with
  | .ok ()   => true
  | .error e => panic! s!"sendResponse failed: {e}"

unsafe axiom receiveRequestsImplCorrect : receiveRequests = receiveRequestsImpl

@[csimp]
unsafe def receiveRequests_csimp : receiveRequests = receiveRequestsImpl :=
  receiveRequestsImplCorrect

unsafe axiom sendResponseImplCorrect : sendResponse = sendResponseImpl

@[csimp]
unsafe def sendResponse_csimp : sendResponse = sendResponseImpl :=
  sendResponseImplCorrect

-- SMOKE TEST: paste a JSON string identical to what server.py would emit and
-- verify that fromJson? produces a well-formed HTTP.Request.
#eval do
  let raw := "{\"method\":\"POST\",\"target\":\"/addTask\",\"version\":\"HTTP/1.1\",\"headers\":{\"Content-Type\":\"application/json\"},\"body\":\"{\\\"userId\\\":\\\"alex\\\",\\\"description\\\":\\\"do homework\\\"}\"}"
  let j   ← IO.ofExcept (Lean.Json.parse raw)
  let req ← IO.ofExcept ((Lean.fromJson? j : Except String HTTP.Request))
  IO.println (repr req)

end HTTP
