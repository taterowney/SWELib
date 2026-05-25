import Lean
import SWELib.Protocols.HTTP
import SWELib.Implementation.HTTPServerInit
import Qq.Macro

namespace HTTP

open Lean Elab Meta Command Term Expr Qq Json


/-- Decode a JSON object whose values are all strings into an assoc list. -/
private def jsonToHeaders (j : Json) : Except String (List (String × String)) := do
  let obj ← j.getObj?
  obj.toList.mapM (fun (k, v) => do pure (k, ← v.getStr?))

/-- Encode an assoc list of headers as a JSON object of strings. -/
private def headersToJson (headers : List (String × String)) : Json :=
  Json.mkObj (headers.map (fun (k, v) => (k, Json.str v)))

/-- Parse a request line emitted by `server.py`:
    `{"method", "target", "version", "headers", "body"}`. -/
instance : FromJson HTTP.Request where
  fromJson? := fun j => do
    let method ← j.getObjValAs? String "method"
    let target ← j.getObjValAs? String "target"
    let version ← j.getObjValAs? String "version"
    let headers ← jsonToHeaders (← j.getObjVal? "headers")
    match method with
    | "POST" =>
      let body ← j.getObjValAs? String "body"
      pure (HTTP.Request.POST { target, HTTPversion := version, headers, body })
    | "GET" =>
      if h : (GET.URLrepr target headers).length < 2048 then
        pure (HTTP.Request.GET { target, HTTPversion := version, headers, hlength := h })
      else
        throw s!"GET request URL exceeds 2048 characters"
    | "OPTIONS" =>
      pure (HTTP.Request.OPTIONS { target, HTTPversion := version, headers })
    | other => throw s!"unsupported HTTP method: {other}"

instance : ToJson HTTP.Request where
  toJson := fun req =>
    match req with
    | HTTP.Request.GET getReq =>
      Json.mkObj [
        ("method", Json.str "GET"),
        ("target", Json.str getReq.target),
        ("version", Json.str getReq.HTTPversion),
        ("headers", headersToJson getReq.headers),
        ("body", Json.str "") -- GET requests have no body
      ]
    | HTTP.Request.POST postReq =>
      Json.mkObj [
        ("method", Json.str "POST"),
        ("target", Json.str postReq.target),
        ("version", Json.str postReq.HTTPversion),
        ("headers", headersToJson postReq.headers),
        ("body", Json.str postReq.body)
      ]
    | HTTP.Request.OPTIONS optionsReq =>
      Json.mkObj [
        ("method", Json.str "OPTIONS"),
        ("target", Json.str optionsReq.target),
        ("version", Json.str optionsReq.HTTPversion),
        ("headers", headersToJson optionsReq.headers),
        ("body", Json.str "") -- OPTIONS requests have no body
      ]

/-- Serialize a response as `{"version", "status", "reason", "headers", "body"}`. -/
instance : ToJson HTTP.Response where
  toJson := fun r => Json.mkObj [
    ("version", Json.str r.HTTPversion),
    ("status", toJson r.statusCode),
    ("reason", Json.str r.reasonPhrase),
    ("headers", headersToJson r.headers),
    ("body", Json.str r.body) ]


@[never_extract, noinline]
unsafe def receiveRequestsImpl : RequestStream :=
  { next? := fun _ =>

  let res := unsafeIO do
    let proc ← match ← HTTPServerProc.get with
    | some proc => pure proc
    | none =>
      let proc ← IO.Process.spawn {
        processFlags with
          cmd := "python3"
          args := #["/Users/trowney/Desktop/Code/SWELib/scripts/http_tool/server.py", "8000"]
      }
      HTTPServerProc.set (some proc)
      pure proc

    let mut req := ""
    while req.isEmpty do
      req ← proc.stdout.getLine
    let parsed ← match Json.parse req with
    | .ok p => pure p
    | .error err =>
      throw <| IO.userError s!"Failed to parse request line as JSON: {err} (request is {req})"

    IO.println s!"Received request JSON: {parsed}"

    let parsed ← match (fromJson? parsed : Except String Request) with
    | .ok p => pure p
    | .error err =>
      throw <| IO.userError s!"Failed to parse request JSON: {err}"
    pure parsed

  match res with
  | .ok p => some (p, receiveRequestsImpl)
  | .error e => panic! s!"Failed to receive request: {e}"
  }


@[never_extract, noinline]
unsafe def sendResponseImpl (res : HTTP.Response) : Bool :=
  let res := unsafeIO do
    IO.println s!"Sending response: {toJson res}"
    let resJson := toJson res
    let resStr := resJson.compress
    match ← HTTPServerProc.get with
    | some proc =>
      proc.stdin.putStrLn resStr
      proc.stdin.flush
    | none =>
      throw <| IO.userError "No server process found to send response to"

  match res with
  | .ok () => true
  | .error e => panic! s!"Failed to send response: {e}"



unsafe axiom receiveRequestsImplCorrect : receiveRequests = receiveRequestsImpl

@[csimp]
unsafe def receiveRequestsImpl_eq_receiveRequests : receiveRequests = receiveRequestsImpl := receiveRequestsImplCorrect


unsafe axiom sendResponseImplCorrect : sendResponse = sendResponseImpl

@[csimp]
unsafe def sendResponseImpl_eq_sendResponse : sendResponse = sendResponseImpl := sendResponseImplCorrect


end HTTP

open HTTP Lean.Json Lean.ToJson



def test : IO Unit := do

  for req in receiveRequests do
    IO.println s!"Received request: {toJson req}"

    let response : Response := {
      HTTPversion := "HTTP/1.1",
      statusCode := 200,
      reasonPhrase := "OK",
      headers := [
        ("Content-Type", "text/plain"),
        ("Access-Control-Allow-Origin", "*")
        ],
      body := "Request received!"
    }

    if !sendResponse response then
      IO.println s!"Failed to send response: {response}"



-- #eval test
