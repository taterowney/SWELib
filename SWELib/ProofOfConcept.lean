import SWELib.Protocols.SQL
import SWELib.Protocols.HTTP
import SWELib.Semantics.RelationalDatabase.Query


/-
Want to verify a simple server that handles requests to query user emails.
The server should return a 200 OK response with the email if the user is found, and a 404 Not Found response if the user is not found.
-/

/-- Types that describes the *semantics* of what the backend should do:
We take in a query consisting of someone's username... -/
structure UserEmailQuery where
  username : String

/-- ...and return their registered email if found, or indicate that the user was not found. -/
inductive UserEmailResult
  | success (email : String)
  | userNotFound


open POST


/-- A POST HTTP request from a user is converted into a `UserEmailQuery` if the target is `/queryEmail`. -/
def UserEmailQuery.ofPOSTRequest (req : Request) : Option UserEmailQuery :=
  if req.target = "/queryEmail" then
    some { username := req.body }
  else
    none


/-- Once we have a `UserEmailQuery`, we can convert it into an SQL query to fetch information from the database -/
def UserEmailQuery.toSQLQuery (query : UserEmailQuery) : SQL.Query :=
  SQL.Query.Select "users" ["email"] (some (SQL.Where.Equal "username" (.StringVal query.username))) none


/-- Once we have a `UserEmailQuery`, we can convert it into a `UserEmailResult` by querying the database -/
def UserEmailQuery.toResult (query : UserEmailQuery) (db : RelationalDatabase) : UserEmailResult :=
  match db.runQuery query.toSQLQuery with
  | Except.ok (data, _) =>
    match data with
    | [row] =>
      match row with
      | [val] =>
        match val with
        | .StringVal email => UserEmailResult.success email
        | _ => UserEmailResult.userNotFound
      | _ => UserEmailResult.userNotFound
    | _ => UserEmailResult.userNotFound
  | Except.error _ => UserEmailResult.userNotFound


/-- Finally, we can convert a `UserEmailResult` into an `HTTP.Response` to send information back to the user -/
instance : Coe UserEmailResult HTTP.Response where
  coe
    | UserEmailResult.success email =>
      { HTTPversion := "HTTP/1.1", statusCode := 200, reasonPhrase := "OK", headers := [], body := email }
    | UserEmailResult.userNotFound =>
      { HTTPversion := "HTTP/1.1", statusCode := 404, reasonPhrase := "Not Found", headers := [], body := "" }



/-- Now, we string them all together -/
def server (db : RelationalDatabase) : HTTP.Request → HTTP.Response
  | req =>
    match req.toPOST with
    | some postReq =>
      match UserEmailQuery.ofPOSTRequest postReq with
      | some query => query.toResult db
      | none => { HTTPversion := "HTTP/1.1", statusCode := 400, reasonPhrase := "Bad Request", headers := [], body := "" }
    | none => { HTTPversion := "HTTP/1.1", statusCode := 405, reasonPhrase := "Method Not Allowed", headers := [], body := "" }







def example_request : HTTP.Request :=
  .POST { HTTPversion := "HTTP/1.1", headers := [], body := "alice", target := "/queryEmail"}

def empty_db : RelationalDatabase := RelationalDatabase.ofList [("users", RelationalDatabase.Table.empty [("username", .STRING), ("email", .STRING)])]



/- We can run the code we just made and see what it outputs -/
#eval do
  let response := server empty_db example_request
  println! s!"Response from server:\n\n{response}\n\n\n"

  let db := match RelationalDatabase.runQuery empty_db <| SQL.Query.Insert "users" [("username", .StringVal "alice"), ("email", .StringVal "alice@example.com")] with
  | Except.ok (_, newDb) =>  newDb
  | Except.error _ => panic! "Failed to insert user into database"
  println! s!"Database after inserting user:\n\n{db}\n\n"

  let response := server db example_request
  println! s!"Response from server:\n\n{response}"



/- We can also prove theorems about it! -/


/-- `empty_db` has an empty `users` table, so the query for `username = "alice"` returns no rows and the server responds 404 (not 200). -/
example : (server empty_db example_request).statusCode = 404 := by rfl




/-- A database that already contains `alice` -/
def example_db : RelationalDatabase :=
  RelationalDatabase.ofTable "users" [("username", .STRING), ("email", .STRING)]
    [[("username", .StringVal "alice"), ("email", .StringVal "alice@example.com")]]

/-- With `alice` present, the same request now yields a 200 OK. -/
example : (server example_db example_request).statusCode = 200 := by rfl




/-- The server responds with either 200 OK or 404 Not Found for a `UserEmailQuery` (no other error codes are returned) -/
example (req : POST.Request) (h1 : req.target = "/queryEmail") (db : RelationalDatabase) :
  (server db <| HTTP.Request.POST req).statusCode = 200 ∨
  (server db <| HTTP.Request.POST req).statusCode = 404 := by

  unfold server
  simp [HTTP.Request.toPOST, UserEmailQuery.ofPOSTRequest]
  rw [h1]
  simp only [↓reduceIte]
  match h : ({ username := req.body } : UserEmailQuery).toResult db with
  | UserEmailResult.success _ =>
    left
    rfl
  | UserEmailResult.userNotFound =>
    right
    rfl
