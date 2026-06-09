import SWELib.Protocols.SQL
import SWELib.Protocols.HTTP
import SWELib.Semantics.RelationalDatabase.Query
import SWELib.Implementation
import SWELib.Utils


open Lean.Json SWELib HTTP RelationalDatabase


/-- Structure representing the semantics of what the server is supposed to act on;
either add a task for a given user or get all tasks for a given user -/
inductive UserRequest
  | addTask (userId : String) (task : String)
  | getTasks (userId : String)

/-- Structure representing the semantics of the server's response;
either a list of tasks for a given user or a confirmation that a task was added -/
inductive ServerResponse
  | tasks (tasks : List String)
  | taskAdded


abbrev ServerState := RelationalDatabase


/-- Handles a user request by updating the server state and returning a response -/
def handleRequest (req : UserRequest) (state : ServerState) : ServerResponse × ServerState :=
  match req with
  | UserRequest.addTask userId task =>
    let query := SQL.Query.Insert "tasks" [("userId", userId), ("description", task)]

    let newState := match state.runQuery query with
      | Except.ok (_, new) => new
      | Except.error _ => state

    (ServerResponse.taskAdded, newState)

  | UserRequest.getTasks userId =>
    let query := SQL.Query.Select "tasks" ["description"] (some <| SQL.Where.Equal "userId" userId) none
    let tasks? := state.runQuery query
    let tasks := match tasks? with
      | Except.ok (data, _) => data.map (fun row => match row with
        | [x] => match x with
          | .StringVal s => s
          | _ => ""
        | _ => "")
      | Except.error _ => []
    (ServerResponse.tasks tasks, state)



/- HTTP responses for various requests -/

def ok : HTTP.Response :=
  { HTTPversion := "HTTP/1.1", statusCode := 200, reasonPhrase := "OK", headers := [("Access-Control-Allow-Origin", "*")], body := "" }

def badRequest : HTTP.Response :=
  { HTTPversion := "HTTP/1.1", statusCode := 400, reasonPhrase := "Bad Request", headers := [("Access-Control-Allow-Origin", "*")], body := "" }

def tasksResponse (tasks : List String) : HTTP.Response :=
  { HTTPversion := "HTTP/1.1", statusCode := 200, reasonPhrase := "OK", headers := [("Access-Control-Allow-Origin", "*")], body := (Lean.ToJson.toJson tasks).compress }

def optionsResponse : HTTP.Response :=
  { HTTPversion := "HTTP/1.1", statusCode := 204, reasonPhrase := "No Content", headers := [("Access-Control-Allow-Methods", "POST, OPTIONS"), ("Access-Control-Allow-Origin", "*"), ("Access-Control-Allow-Headers", "Content-Type, Authorization"), ("Access-Control-Max-Age", "86400")], body := "" }




/-- Full HTTP server implementation: converts HTTP requests to UserRequests (defined above),
handles them with `handleRequest`, and converts the ServerResponse back to HTTP responses. -/
def server (req : HTTP.Request) (state : ServerState) : HTTP.Response × ServerState :=
  match req with
  | .POST { target := "/addTask", body := body, HTTPversion := _, headers := _ } =>
    match parse body with
    | .ok j =>
      match (j.getObjVal? "userId", j.getObjVal? "description") with
      | (.ok (.str userId), .ok (.str description)) =>
        let request := UserRequest.addTask userId description
        let (_, newState) := handleRequest request state
        (ok, newState)
      | _ => (badRequest, state)
    | .error _ => (badRequest, state)
  | .POST { target := "/getTasks", HTTPversion := _, headers := _, body := body } =>
    match parse body with
    | .ok j =>
      match j.getObjVal? "userId" with
      | .ok (.str userId) =>
        let request := UserRequest.getTasks userId
        let (resp, newState) := handleRequest request state
        match resp with
        | ServerResponse.tasks tasks => (tasksResponse tasks, newState)
        | ServerResponse.taskAdded => (ok, newState)
      | _ => (badRequest, state)
    | .error _ => (badRequest, state)
  | .OPTIONS { target := "/addTask", HTTPversion := _, headers := _ } => (optionsResponse, state)
  | .OPTIONS { target := "/getTasks", HTTPversion := _, headers := _ } => (optionsResponse, state)
  | _ => (badRequest, state)


/-- Initial database state with the correct tables, columns, etc. -/
def database :=
  let db := RelationalDatabase.ofList []
  let db := db.runQuery (SQL.Query.DropTable true "tasks")
  match db with
  | Except.ok (_, db) =>
    let db := db.runQuery (SQL.Query.CreateTable true "tasks" [("userId", CellType.STRING), ("description", CellType.STRING)])
    match db with
    | Except.ok (_, db) => db
    | Except.error _ => RelationalDatabase.ofList []
  | Except.error _ => RelationalDatabase.ofList []


/-- Runs the HTTP server, handling requests as they arrive and keeping track of the server state -/
def runServer : UInt32 := Id.run do
  let mut state := database
  for req in HTTP.receiveRequests do
    let (resp, newState) := server req state
    if !HTTP.sendResponse resp then
      return 1
    state := newState
  return 0




def main (_ : List String) : IO UInt32 := do
  pure runServer


#print compiler axioms runServer



/-- Invariant stating that the server's database always has a "tasks" table with the correct columns and types -/
def ServerStateInvariant (db : ServerState) : Prop :=
  ∃ h1 : "tasks" ∈ db.tables,
    let table := db.getTable ⟨"tasks", h1⟩;
    ∃ h2 : table.columns = {"userId", "description"},
      table.columnTypes ⟨"userId", by rw [h2]; decide⟩ = CellType.STRING ∧ table.columnTypes ⟨"description", by rw [h2]; decide⟩ = CellType.STRING

/-- The initial state of the server's database satisfies the invariant -/
theorem ServerStateInvariantInit : ServerStateInvariant database := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · rfl
  · rfl

/-- The server's database invariant is preserved after handling any user request -/
theorem ServerStateInvariantPreserved (db : ServerState) (req : UserRequest) (h : ServerStateInvariant db)
  : ServerStateInvariant (handleRequest req db).2 := by
  cases req with
  | getTasks _ => exact h
  | addTask userId task =>
    obtain ⟨h1, h2, h3, h4⟩ := h
    show ServerStateInvariant
      (match db.runQuery (SQL.Query.Insert "tasks"
        [("userId", (userId : CellValue)), ("description", (task : CellValue))]) with
      | Except.ok (_, new) => new
      | Except.error _ => db)
    have hCols : ∀ (p : String × CellValue),
        p ∈ [("userId", (userId : CellValue)), ("description", (task : CellValue))] →
        p.1 ∈ (db.getTable ⟨"tasks", h1⟩).columns := by
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rw [h2]
      rcases hp with rfl | rfl
      · show "userId" ∈ ({"userId", "description"} : Finset String); decide
      · show "description" ∈ ({"userId", "description"} : Finset String); decide
    have hVals : ∀ (p : String × CellValue),
        p ∈ [("userId", (userId : CellValue)), ("description", (task : CellValue))] →
        ∀ hp : p.1 ∈ (db.getTable ⟨"tasks", h1⟩).columns,
          p.2.hasType ((db.getTable ⟨"tasks", h1⟩).columnTypes ⟨p.1, hp⟩) = true := by
      intro p hp hp1
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · rw [h3]; rfl
      · rw [h4]; rfl
    have hQ : db.runQuery (SQL.Query.Insert "tasks"
        [("userId", (userId : CellValue)), ("description", (task : CellValue))]) =
        Except.ok ([], runInsert db "tasks" h1 _ hCols hVals) := by
      simp only [runQuery, dif_pos h1, dif_pos hCols, dif_pos hVals]
      rfl
    rw [hQ]
    refine ⟨h1, h2, ?_, ?_⟩
    · exact h3
    · exact h4





/-- Helper to return the "tasks" table from the server state -/
def tasksTable (db : ServerState) (h : ServerStateInvariant db) : Table :=
  db.getTable ⟨"tasks", by rcases h with ⟨h1, _⟩; exact h1⟩

/-- Helper to return the "userId" column from the "tasks" table -/
def userIdColumn (db : ServerState) (h : ServerStateInvariant db) :
  { colName // colName ∈ (db.getTable ⟨"tasks", by rcases h with ⟨h1, _⟩; exact h1⟩).columns } :=
  ⟨"userId", by rcases h with ⟨_, ⟨h2, _⟩⟩; rw [h2]; decide⟩

/-- Helper to return the "description" column from the "tasks" table -/
def descriptionColumn (db : ServerState) (h : ServerStateInvariant db) :
  { colName // colName ∈ (db.getTable ⟨"tasks", by rcases h with ⟨h1, _⟩; exact h1⟩).columns } :=
  ⟨"description", by rcases h with ⟨_, ⟨h2, _⟩⟩; rw [h2]; decide⟩





/-- The server always returns one of the expected error codes (200 OK, 204 No Content, or 400 Bad Request) -/
theorem returnedErrorCodes (req : HTTP.Request) (state : ServerState) :
  let (resp, _) := server req state
  resp.statusCode = 400 ∨ resp.statusCode = 204 ∨ resp.statusCode = 200 := by
  simp only [server]
  repeat' split
  all_goals first
    | exact Or.inl rfl
    | exact Or.inr (Or.inl rfl)
    | exact Or.inr (Or.inr rfl)






/-- Any `getTasks` request cannot return a nonempty task that does not belong to the user -/
theorem userDataSecure (user : String) (task : String) (db : RelationalDatabase) (inv : ServerStateInvariant db)
  (h_task : task ≠ "")
  (notInDatabase : ∀ entry, entry ∈ (tasksTable db inv |>.data) →
    (entry (userIdColumn db inv) ≠ user ∨ entry (descriptionColumn db inv) ≠ task))
  : ∃ tasks, handleRequest (.getTasks user) db = ⟨.tasks tasks, db⟩ ∧ task ∉ tasks := by



  refine ⟨_, rfl, ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := inv
  have hUserMem : "userId" ∈ (db.getTable ⟨"tasks", h1⟩).columns := by rw [h2]; decide
  have hDescMem : "description" ∈ (db.getTable ⟨"tasks", h1⟩).columns := by rw [h2]; decide
  have hCols : (["description"] : List String).toFinset ⊆ (db.getTable ⟨"tasks", h1⟩).columns := by
    intro x hx; simp at hx; subst hx; exact hDescMem
  have hNodup : (["description"] : List String).Nodup := by decide
  have hW : (SQL.Where.Equal "userId" (user : CellValue)).well_formed
      (db.getTable ⟨"tasks", h1⟩) = true := by
    show (if h : "userId" ∈ _ then _ else _) = true
    rw [dif_pos hUserMem, h3]; rfl
  have hQ : db.runQuery (SQL.Query.Select "tasks" ["description"]
      (some (SQL.Where.Equal "userId" (user : CellValue))) none) =
      Except.ok (runSelect db "tasks" h1 ["description"] hNodup hCols
        (some (SQL.Where.Equal "userId" (user : CellValue))) hW none rfl) := by
    simp only [runQuery, dif_pos h1, dif_pos hNodup, dif_pos hCols, dif_pos hW,
      dif_pos (c := True) trivial]
  intro hMem
  rw [hQ] at hMem
  -- Reduce the match and the runSelect to a single map over runWhere
  change task ∈ ((runWhere (SQL.Where.Equal "userId" (user : CellValue))
      (db.getTable ⟨"tasks", h1⟩)).map _).map _ at hMem
  rw [List.map_map, List.mem_map] at hMem
  obtain ⟨row, hrow, hrowEq⟩ := hMem
  -- row passed the WHERE filter
  have hrowIn : row ∈ (db.getTable ⟨"tasks", h1⟩).data := by
    unfold runWhere at hrow
    exact (List.mem_filter.mp hrow).1
  have hUserEq : row ⟨"userId", hUserMem⟩ = CellValue.StringVal user := by
    unfold runWhere at hrow
    have h := (List.mem_filter.mp hrow).2
    unfold runWhere.go at h
    rw [dif_pos hUserMem] at h
    exact of_decide_eq_true (by simpa using h)
  -- Apply notInDatabase to row (it's in tasksTable's data)
  have hNot := notInDatabase row hrowIn
  -- userIdColumn ⟨"userId", _⟩ has the same membership proof up to subtype eq
  have hUserId : row (userIdColumn db ⟨h1, h2, h3, h4⟩) = CellValue.StringVal user := by
    show row ⟨"userId", _⟩ = _
    exact hUserEq
  have hDescNe : row (descriptionColumn db ⟨h1, h2, h3, h4⟩) ≠ CellValue.StringVal task := by
    rcases hNot with hU | hD
    · exact absurd hUserId hU
    · exact hD
  have hDescNe' : row ⟨"description", hDescMem⟩ ≠ CellValue.StringVal task := by
    show row ⟨"description", _⟩ ≠ _
    exact hDescNe
  -- Now analyze the map result
  have hType : (row ⟨"description", hDescMem⟩).hasType CellType.STRING = true := by
    rw [← h4]
    exact (db.getTable ⟨"tasks", h1⟩).dataHasTypes row hrowIn ⟨"description", hDescMem⟩
  -- hrowEq says: (match row ⟨"description", _⟩ with ...) = task
  simp only [Function.comp] at hrowEq
  -- The cols list is computed; reduce it
  change (match [row ⟨"description", hDescMem⟩] with
    | [x] => match x with | .StringVal s => s | _ => ""
    | _ => "") = task at hrowEq
  simp only at hrowEq
  cases hd : row ⟨"description", hDescMem⟩ with
  | StringVal s =>
    rw [hd] at hrowEq
    simp at hrowEq
    exact hDescNe' (hd.trans (by rw [hrowEq]))
  | NullVal =>
    rw [hd] at hrowEq
    simp at hrowEq
    exact h_task hrowEq.symm
  | IntVal _ =>
    rw [hd] at hType
    simp [CellValue.hasType] at hType
  | BoolVal _ =>
    rw [hd] at hType
    simp [CellValue.hasType] at hType
