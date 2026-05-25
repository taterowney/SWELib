import SWELib.Protocols.SQL
import SWELib.Semantics.RelationalDatabase.Query


namespace RelationalDatabase

open RelationalDatabase SQL Lean Json


instance : ToString CellType where
  toString := fun t =>
    match t with
    | CellType.INT => "INT"
    | CellType.STRING => "VARCHAR"
    | CellType.BOOL => "BOOL"


instance : ToString CellValue where
  toString := fun v =>
    match v with
    | CellValue.IntVal n => toString n
    | CellValue.StringVal s => s!"'{s}'"
    | CellValue.BoolVal b => toString b
    | CellValue.NullVal => "NULL"


instance : ToString Where where
  toString := fun c =>
    let rec go := fun w =>
      match w with
      | Where.Equal col val => s!"{col} = {val}"
      | Where.And w1 w2 => s!"({go w1} AND {go w2})"
      | Where.Or w1 w2 => s!"({go w1} OR {go w2})"
      | Where.Not w => s!"NOT ({go w})"
    s!"WHERE {go c}"

instance : ToString OrderBy where
  toString := fun o =>
    s!"ORDER BY {String.join <| o.columns.intersperse ", "} {match o.order with | SortOrder.Ascending => "ASC" | SortOrder.Descending => "DESC"}"

instance : ToString Query where
  toString := fun q =>
    match q with
    | Query.Select table cols where_ orderby =>
      let whereStr := match where_ with
        | none => ""
        | some w => s!" {w}"
      let orderByStr := match orderby with
        | none => ""
        | some o => s!" {o}"
      s!"SELECT {String.join <| cols.intersperse ", "} FROM {table}{whereStr}{orderByStr};"
    | Query.Insert table colsVals =>
      let (cols, vals) := List.unzip colsVals
      s!"INSERT INTO {table} ({String.join <| cols.intersperse ", "}) VALUES ({String.join <| vals.map toString |>.intersperse ", "});"
    | Query.Update table setClauses where_ =>
      let setStr := String.join <| setClauses.map (fun (col, val) => s!"{col} = {val}") |>.intersperse ", "
      let whereStr := match where_ with
        | none => ""
        | some w => s!" {w}"
      s!"UPDATE {table} SET {setStr}{whereStr};"
    | Query.Delete table where_ =>
      let whereStr := match where_ with
        | none => ""
        | some w => s!" {w}"
      s!"DELETE FROM {table}{whereStr};"
    | Query.CreateTable ifNotExists table cols =>
      let colsStr := String.join <| cols.map (fun (col, ty) => s!"{col} {ty}") |>.intersperse ", "
      s!"CREATE TABLE {if ifNotExists then "IF NOT EXISTS " else ""}{table} ({colsStr});"
    | Query.DropTable ifExists table =>
      s!"DROP TABLE {if ifExists then "IF EXISTS " else ""}{table};"


def CellValue.fromJson (j : Json) : Except String CellValue := do
  match j with
  | Json.num n => pure (CellValue.IntVal  n.toFloat.toInt64.toInt) -- TODO: assuming the invariant that all numbers are integers (and that this conversion works properly)
  | Json.str s => pure (CellValue.StringVal s)
  | Json.bool b => pure (CellValue.BoolVal b)
  | Json.null => pure CellValue.NullVal
  | _ => throw s!"Invalid JSON value for CellValue: {j}"


def parseResponse (q : Query) (s : String) : Except String (List (List CellValue)) := do
  match q with
  | Query.Select _ colNames _ _ =>
    let j ← parse s
    let rowsJson ← j.getArr?
    let res : Array (List CellValue) ← rowsJson.mapM (fun rowJson => do
      colNames.mapM (fun colName => do
        RelationalDatabase.CellValue.fromJson (← rowJson.getObjVal? colName)
      ))
    pure res.toList
  | _ => pure []


unsafe def runQueryImpl (db : RelationalDatabase) (q : Query) : Except String <| List (List CellValue) × RelationalDatabase := do
  let res := unsafeIO do
    let proc ← IO.Process.spawn {
      cmd :=  "scripts/sql.sh",
      stdin := .piped,
      stdout := .piped,
      stderr := .piped
    }
    proc.stdin.putStrLn (toString q)
    proc.stdin.flush
    let output ← proc.stdout.getLine

    let errText ← proc.stderr.readToEnd

    if (← proc.wait) != 0 then
      throw <| IO.userError s!"{errText}"

    pure output

  match res with
  | .ok output => pure ((← parseResponse q output), db)
  | .error err => throw <| s!"{err}"


unsafe axiom runQueryImplCorrect : runQuery = runQueryImpl

@[csimp]
unsafe def runQueryImpl_eq_runQuery : runQuery = runQueryImpl := runQueryImplCorrect



unsafe def test : IO Unit := do
  let db := RelationalDatabase.ofList []
  let q1 : Query := .DropTable true "t"
  let q2 : Query := .CreateTable true "t" [("x", CellType.INT), ("y", CellType.STRING), ("z", CellType.BOOL)]
  let q3 : Query := .Insert "t" [("x", CellValue.IntVal 1), ("y", CellValue.StringVal "test"), ("z", CellValue.BoolVal true)]
  let q4 : Query := .Select "t" ["x", "y", "z"] none none
  for q in [q1, q2, q3, q4] do
     match runQuery db q with
     | .ok (results, _) => IO.println s!"Query results: {results}"
     | .error err => IO.println s!"{err}"

-- #eval test




-- def test1 : Query :=
--   .Insert "t" [("x", CellValue.IntVal 1), ("y", CellValue.IntVal 2)]
-- #eval test1

-- def test2 : Query :=
--   .Select "t" ["x", "y"] (some (Where.Equal "x" (CellValue.IntVal 1))) (some { columns := ["y"], order := SortOrder.Descending })
-- #eval test2

-- def test3 : Query :=
--   .Update "t" [("y", CellValue.IntVal 3), ("z", CellValue.NullVal)] (some (Where.Equal "x" (CellValue.IntVal 1)))
-- #eval test3

-- def test4 : Query :=
--   .Delete "t" (some (Where.Equal "x" (CellValue.StringVal "test")))
-- #eval test4
