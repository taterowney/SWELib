import SWELib.Protocols.HTTP.Endpoint
import SWELib.Protocols.SQL
import SWELib.Semantics.RelationalDatabase.Query
import SWELib.Implementation.HTTPServer

open Lean.Json SWELib HTTP RelationalDatabase

/- JSON DECODABLE / ENCODABLE
   Decode: body -> UTF-8 string -> parse as JSON (fail if either step fails)
   Encode: serialize JSON value back to UTF-8 bytes -/

instance : Decodable Lean.Json where
  decode := fun body =>
    match String.fromUTF8? body with
    | none   => Except.error "body is not valid UTF-8 text"
    | some s => Lean.Json.parse s

instance : Encodable Lean.Json where
  encode := fun j => j.compress.toUTF8

/- SERVER STATE -/

abbrev ServerState := RelationalDatabase

def initialState : ServerState :=
  let db := RelationalDatabase.ofList []
  let db := db.runQuery (SQL.Query.DropTable true "tasks")
  match db with
  | Except.ok (_, db) =>
    let db := db.runQuery (SQL.Query.CreateTable true "tasks"
                  [("userId", CellType.STRING), ("description", CellType.STRING)])
    match db with
    | Except.ok (_, db) => db
    | Except.error _    => RelationalDatabase.ofList []
  | Except.error _ => RelationalDatabase.ofList []

/- REQUEST TYPES
   Typed structs for each endpoint's expected request body.
   The Decodable instance for each does both JSON parsing and field validation,
   so dispatch returns a 400 if any required field is missing or wrong type —
   before handle is called. Handle receives guaranteed-valid input and contains
   only business logic. -/

structure AddTaskReq where
  userId      : String
  description : String

instance : Decodable AddTaskReq where
  decode := fun body =>
    match String.fromUTF8? body with
    | none   => Except.error "body is not valid UTF-8 text"
    | some s =>
      match Lean.Json.parse s with
      | Except.error e => Except.error e
      | Except.ok j    =>
        match j.getObjVal? "userId" with
        | Except.ok (Lean.Json.str userId) =>
          match j.getObjVal? "description" with
          | Except.ok (Lean.Json.str description) =>
            Except.ok { userId, description }
          | _ => Except.error "field 'description' must be a string"
        | _ => Except.error "field 'userId' must be a string"

structure GetTasksReq where
  userId : String

instance : Decodable GetTasksReq where
  decode := fun body =>
    match String.fromUTF8? body with
    | none   => Except.error "body is not valid UTF-8 text"
    | some s =>
      match Lean.Json.parse s with
      | Except.error e => Except.error e
      | Except.ok j    =>
        match j.getObjVal? "userId" with
        | Except.ok (Lean.Json.str userId) => Except.ok { userId }
        | _ => Except.error "field 'userId' must be a string"

/- ENDPOINTS -/

def addTaskEndpoint : Endpoint ServerState where
  path   := ["addTask"]
  method := ⟨"POST", by decide⟩
  handle := fun (req : AddTaskReq) db =>
    let query := SQL.Query.Insert "tasks" [("userId", req.userId), ("description", req.description)]
    match db.runQuery query with
    | Except.ok (_, newDb) => Except.ok (Lean.Json.null, newDb)
    | Except.error msg     => Except.error msg

def getTasksEndpoint : Endpoint ServerState where
  path   := ["getTasks"]
  method := ⟨"POST", by decide⟩
  handle := fun (req : GetTasksReq) db =>
    let query := SQL.Query.Select "tasks" ["description"]
                   (some (SQL.Where.Equal "userId" req.userId)) none
    match db.runQuery query with
    | Except.ok (data, newDb) =>
      let tasks := List.map (fun row => match row with
        | [x] => match x with
          | CellValue.StringVal s => s
          | _  => "should be unreachable"
        | _ => "should be unreachable") data
      Except.ok (Lean.ToJson.toJson tasks, newDb)
    | Except.error msg => Except.error msg

def taskEndpoints : List (Endpoint ServerState) :=
  [addTaskEndpoint, getTasksEndpoint]


def runServer : UInt32 := Id.run do
   let mut state := initialState
   for req in HTTP.receiveRequests do
     let (resp, newState) := dispatch taskEndpoints req state
     if !HTTP.sendResponse resp then
       return 1
     state := newState
   return 0

def main (_ : List String) : IO UInt32 :=
  pure runServer
