/- Implements querying via SQL (described in `SWELib.Protocols.SQL`) for `RelationalDatabase` -/
import SWELib.Semantics.RelationalDatabase.Basic
import SWELib.Protocols.SQL

namespace SQL

/-- Check if a WHERE clause is well-formed with respect to a given table (i.e. all referenced columns exist in the table and all values have the correct type) -/
def Where.well_formed (w : Where) (table : RelationalDatabase.Table) : Bool :=
  match w with
  | Where.Equal colName val
  -- | Where.NotEqual colName val
  -- | Where.LessThan colName val
  -- | Where.GreaterThan colName val
  -- | Where.LessThanOrEqual colName val
  -- | Where.GreaterThanOrEqual colName val
   =>
    if h : colName ∈ table.columns then
      val.hasType (table.columnTypes ⟨colName, h⟩)
    else
      False
  | Where.And left right => Where.well_formed left table ∧ Where.well_formed right table
  | Where.Or left right => Where.well_formed left table ∧ Where.well_formed right table
  | Where.Not clause => Where.well_formed clause table


end SQL


namespace RelationalDatabase
open SQL

/-- Evaluate a WHERE clause on a table, filtering rows that satisfy the clause. -/
def runWhere (w : Where) (table : RelationalDatabase.Table) : List ({colName : String // colName ∈ table.columns} → CellValue) :=
  table.data.filter (fun row =>
    let rec go := fun (w' : Where) =>
      match w' with
      | .Equal col val =>
        if h : col ∈ table.columns then
          row ⟨col, h⟩ == val
        else false
      | .And left right => go left && go right
      | .Or left right => go left || go right
      | .Not clause => !go clause
    go w
  )

-- def runOrderBy (orderBy : OrderBy) (table : RelationalDatabase.Table) (wellformed : orderBy.columns.Nodup ∧ orderBy.columns.toFinset ⊆ table.columns) (rows : List ({colName : String // colName ∈ table.columns} → CellValue)) : List ({colName : String // colName ∈ table.columns} → CellValue) :=
--   rows.mergeSort (fun a b =>
--     let rec go := fun (cols : List String) =>
--       match cols with
--       | [] => false -- tie, maintain original order
--       | col :: rest =>
--         let h : col ∈ table.columns := by
--           sorry
--         let aVal := a ⟨col, h⟩
--         let bVal := b ⟨col, h⟩
--         if aVal == bVal then go rest
--         else match orderBy.order with
--              | SortOrder.Ascending => aVal.compare bVal (table.columnTypes ⟨col, h⟩) (by
--               unfold CellValue.hasType
--               have := table.dataHasTypes) (by assumption) == Ordering.lt
--              | SortOrder.Descending => aVal ≥ bVal
--     go orderBy.columns
--   )


/-- Evaluate a SELECT query on a database, returning the selected columns and the updated database. -/
def runSelect (db : RelationalDatabase)
  (table : String) (hTable : table ∈ db.tables)
  (columnNames : List String) (_hColumnNamesDistinct : columnNames.Nodup) (hColumnNamesExist : columnNames.toFinset ⊆ (db.getTable ⟨table, hTable⟩).columns)
  (whereClause : Option Where) (hWhereClauseWellFormed : (match whereClause with
    | some w => w.well_formed (db.getTable ⟨table, hTable⟩)
    | none => true) = true)
    (orderByClause : Option OrderBy) (_hOrderByWellFormed : (match orderByClause with
      | some ob => ob.columns.Nodup ∧ ob.columns.toFinset ⊆ (db.getTable ⟨table, hTable⟩).columns
      | none => true) = true)
  : List (List CellValue) × RelationalDatabase :=

  let table := db.getTable ⟨table, hTable⟩

  let cols : List {colName : String // colName ∈ table.columns} := columnNames.pmap
    (fun colName (h : colName ∈ columnNames) => ⟨colName,
      Finset.mem_of_subset hColumnNamesExist (List.mem_toFinset.mpr h)⟩)
    (fun _ h => h)

  let out := match whereClause with
  | some where_ =>
    runWhere where_ table |>.map (fun row => cols.map (fun col => row col))
  | none =>
    table.data.map (fun row => cols.map (fun col => row col))

  -- TODO: order_by stuff

  ⟨out, db⟩


/-- Run an INSERT query on a database, returning the updated database. -/
def runInsert (db : RelationalDatabase) (table : String) (hTable : table ∈ db.tables)
    (columns_values : List (String × CellValue))
    (hColumnsExist : ∀ (p : String × CellValue), p ∈ columns_values →
      p.1 ∈ (db.getTable ⟨table, hTable⟩).columns)
    (hValueWellTyped : ∀ (p : String × CellValue), p ∈ columns_values →
      ∀ h : p.1 ∈ (db.getTable ⟨table, hTable⟩).columns,
        p.2.hasType ((db.getTable ⟨table, hTable⟩).columnTypes ⟨p.1, h⟩) = true)
    : RelationalDatabase :=
  let tbl := db.getTable ⟨table, hTable⟩
  let newRow : {colName : String // colName ∈ tbl.columns} → CellValue := fun col =>
    match columns_values.find? (fun (p : String × CellValue) => p.1 == col.val) with
    | some p => p.2
    | none => CellValue.NullVal
  have hNewRow : ∀ col, (newRow col).hasType (tbl.columnTypes col) = true := by
    intro col
    show (match columns_values.find? (fun (p : String × CellValue) => p.1 == col.val) with
           | some p => p.2
           | none => CellValue.NullVal).hasType (tbl.columnTypes col) = true
    cases hf : columns_values.find? (fun (p : String × CellValue) => p.1 == col.val) with
    | none => rfl
    | some p =>
      have hmem : p ∈ columns_values := List.mem_of_find?_eq_some hf
      have hpred := List.find?_some hf
      have hpeq : p.1 = col.val := by simpa using hpred
      have hpcol : p.1 ∈ tbl.columns := hColumnsExist p hmem
      have hval := hValueWellTyped p hmem hpcol
      have heq : (⟨p.1, hpcol⟩ : {c : String // c ∈ tbl.columns}) = col :=
        Subtype.ext hpeq
      rw [heq] at hval
      exact hval
  let newTbl : Table :=
    { columns := tbl.columns
      columnTypes := tbl.columnTypes
      data := newRow :: tbl.data
      dataHasTypes := by
        intro row hrow colName
        rcases List.mem_cons.mp hrow with rfl | hold
        · exact hNewRow colName
        · exact tbl.dataHasTypes row hold colName }
  let newDb : RelationalDatabase :=
    { tables := db.tables
      getTable := fun t => if t.val = table then newTbl else db.getTable t }
  newDb


def runCreateTable (db : RelationalDatabase) (table : String) (columns : List (String × CellType)) (_ : table ∉ db.tables) (_ : columns.map Prod.fst |>.Nodup) : RelationalDatabase :=
  let newTbl := Table.empty columns
  { tables := insert table db.tables
    getTable := fun ⟨name, h⟩ =>
      if heq : name = table then newTbl
      else
        have hmem : name ∈ db.tables := by
          rcases Finset.mem_insert.mp h with h' | h'
          · exact absurd h' heq
          · exact h'
        db.getTable ⟨name, hmem⟩ }



def runDropTable (db : RelationalDatabase) (table : String) (_ : table ∈ db.tables) : RelationalDatabase :=
  { tables := db.tables.erase table
    getTable := fun ⟨name, h⟩ =>
      have hmem : name ∈ db.tables := (Finset.mem_erase.mp h).2
      db.getTable ⟨name, hmem⟩ }



/-- Run an SQL query on a database, returning the result and the updated database. -/
def runQuery (db : RelationalDatabase) (q : SQL.Query) : Except String <| List (List CellValue) × RelationalDatabase :=
  match q with
  | SQL.Query.Select table cols whereClause orderByClause =>
    if hTable : table ∈ db.tables then
      if _hColumnNamesDistinct : cols.Nodup then
        if hColumnNamesExist : cols.toFinset ⊆ (db.getTable ⟨table, hTable⟩).columns then
          if hWhereClauseWellFormed : _ then
            if _hOrderByWellFormed : _ then
                Except.ok (runSelect db table hTable cols _hColumnNamesDistinct hColumnNamesExist whereClause hWhereClauseWellFormed orderByClause _hOrderByWellFormed)
              else
                Except.error "Invalid ORDER BY clause: columns do not exist or are not well-formed"
            else
              Except.error "Invalid WHERE clause: conditions do not reference valid columns or have type errors"
          else
            Except.error "Invalid column list: columns must be distinct and exist in the table"
        else
          Except.error "Invalid table name: table does not exist in the database"
    else
      Except.error "Invalid SELECT query: table or columns do not exist or are not well-formed"
  | SQL.Query.Insert table cols_vals =>
    if hTable : table ∈ db.tables then
      if hColumnsExist : ∀ (p : String × CellValue), p ∈ cols_vals →
        p.1 ∈ (db.getTable ⟨table, hTable⟩).columns then
        if hValueWellTyped : ∀ (p : String × CellValue), p ∈ cols_vals →
          ∀ h : p.1 ∈ (db.getTable ⟨table, hTable⟩).columns,
            p.2.hasType ((db.getTable ⟨table, hTable⟩).columnTypes ⟨p.1, h⟩) = true then
          runInsert db table hTable cols_vals hColumnsExist hValueWellTyped |> Except.ok ∘ (fun newDb => ([], newDb))
        else
          Except.error "Invalid INSERT query: some values do not match column types"
      else
        Except.error "Invalid INSERT query: some columns do not exist in the table"
      else
        Except.error "Invalid INSERT query: table does not exist in the database"
  | SQL.Query.CreateTable ifNotExists table columns =>
    if h1 : table ∈ db.tables then
      if ifNotExists then
        Except.ok ([], db)
      else
        Except.error s!"Table {table} already exists"
    else
      let colNames := columns.map Prod.fst
      if h2 : colNames.Nodup then
        Except.ok ([], runCreateTable db table columns h1 h2)
      else
        Except.error "Column names must be distinct"
  | SQL.Query.DropTable ifExists table =>
    if hTable : table ∈ db.tables then
      let newDb := runDropTable db table hTable
      Except.ok ([], newDb)
    else
      if ifExists then
        Except.ok ([], db)
      else
        Except.error s!"Table {table} does not exist"
  | _ => Except.error "TODO"


/-- A SELECT query will run successfully if and only if the columns are distinct and exist in the table. -/
theorem select_ok_iff (db : RelationalDatabase) (table : String) (cols : List String) :
      (∃ x, runQuery db (SQL.Query.Select table cols none none) = Except.ok x)
        ↔ cols.Nodup ∧ if h : table ∈ db.tables then
          cols.toFinset ⊆ (db.getTable ⟨table, h⟩).columns else False := by
  constructor
  · intro ⟨x, hx⟩
    by_cases hTable : table ∈ db.tables
    · by_cases hNodup : cols.Nodup
      · by_cases hCols : cols.toFinset ⊆ (db.getTable ⟨table, hTable⟩).columns
        · exact ⟨hNodup, by rw [dif_pos hTable]; exact hCols⟩
        · simp [runQuery, hTable, hNodup, hCols] at hx
      · simp [runQuery, hTable, hNodup] at hx
    · simp [runQuery, hTable] at hx
  · intro ⟨hNodup, hCols⟩
    by_cases hTable : table ∈ db.tables
    · rw [dif_pos hTable] at hCols
      refine ⟨runSelect db table hTable cols hNodup hCols none rfl none rfl, ?_⟩
      simp only [runQuery, dif_pos hTable, dif_pos hNodup, dif_pos hCols,
        dif_pos (c := True) trivial]
    · rw [dif_neg hTable] at hCols
      exact hCols.elim


/-- A SELECT query with a WHERE clause will run successfully if and only if the columns are distinct and exist in the table, and the WHERE clause is well-formed. -/
theorem select_where_ok_iff (db : RelationalDatabase) (table : String) (cols : List String) (w : SQL.Where) :
      (∃ x, runQuery db (SQL.Query.Select table cols (some w) none) = Except.ok x)
        ↔ cols.Nodup ∧
        if h : table ∈ db.tables then
          cols.toFinset ⊆ (db.getTable ⟨table, h⟩).columns ∧
          w.well_formed (db.getTable ⟨table, h⟩)
        else False := by
  constructor
  · intro ⟨x, hx⟩
    by_cases hTable : table ∈ db.tables
    · by_cases hNodup : cols.Nodup
      · by_cases hCols : cols.toFinset ⊆ (db.getTable ⟨table, hTable⟩).columns
        · by_cases hW : w.well_formed (db.getTable ⟨table, hTable⟩) = true
          · exact ⟨hNodup, by rw [dif_pos hTable]; exact ⟨hCols, hW⟩⟩
          · simp [runQuery, hTable, hNodup, hCols, hW] at hx
        · simp [runQuery, hTable, hNodup, hCols] at hx
      · simp [runQuery, hTable, hNodup] at hx
    · simp [runQuery, hTable] at hx
  · intro ⟨hNodup, hRest⟩
    by_cases hTable : table ∈ db.tables
    · rw [dif_pos hTable] at hRest
      obtain ⟨hCols, hW⟩ := hRest
      refine ⟨runSelect db table hTable cols hNodup hCols (some w) hW none rfl, ?_⟩
      simp only [runQuery, dif_pos hTable, dif_pos hNodup, dif_pos hCols, dif_pos hW,
        dif_pos (c := True) trivial]
    · rw [dif_neg hTable] at hRest
      exact hRest.elim


/-- An INSERT query will run successfully if and only if all columns exist in the table and all values being inserted have the correct type. -/
theorem insert_ok_iff (db : RelationalDatabase) (table : String) (cols_vals : List (String × CellValue)) :
      (∃ x, runQuery db (SQL.Query.Insert table cols_vals) = Except.ok x)
        ↔ if hTable : table ∈ db.tables then
          (∀ p ∈ cols_vals, p.1 ∈ (db.getTable ⟨table, hTable⟩).columns) ∧
            (∀ p ∈ cols_vals,
              ∀ h : p.1 ∈ (db.getTable ⟨table, hTable⟩).columns,
                p.2.hasType ((db.getTable ⟨table, hTable⟩).columnTypes ⟨p.1, h⟩) = true)
          else False := by
  constructor
  · intro ⟨x, hx⟩
    by_cases hTable : table ∈ db.tables
    · rw [dif_pos hTable]
      simp only [runQuery, dif_pos hTable] at hx
      by_cases hCols : ∀ (p : String × CellValue), p ∈ cols_vals →
          p.1 ∈ (db.getTable ⟨table, hTable⟩).columns
      · rw [dif_pos hCols] at hx
        by_cases hVals : ∀ (p : String × CellValue), p ∈ cols_vals →
            ∀ h : p.1 ∈ (db.getTable ⟨table, hTable⟩).columns,
              p.2.hasType ((db.getTable ⟨table, hTable⟩).columnTypes ⟨p.1, h⟩) = true
        · exact ⟨hCols, hVals⟩
        · rw [dif_neg hVals] at hx; simp at hx
      · rw [dif_neg hCols] at hx; simp at hx
    · simp only [runQuery, dif_neg hTable] at hx; simp at hx
  · intro h
    by_cases hTable : table ∈ db.tables
    · rw [dif_pos hTable] at h
      obtain ⟨hCols, hVals⟩ := h
      refine ⟨([], runInsert db table hTable cols_vals hCols hVals), ?_⟩
      simp only [runQuery, dif_pos hTable, dif_pos hCols, dif_pos hVals]
      rfl
    · rw [dif_neg hTable] at h
      exact h.elim

/-- A well-formed SELECT query (with no WHERE, etc.) will return a non-empty result if and only if the table contains data. -/
theorem select_nonempty_iff (db : RelationalDatabase) (table : String) (hTable : table ∈ db.tables) (cols : List String)
    (hNodup : cols.Nodup) (hCols : cols.toFinset ⊆ (db.getTable ⟨table, hTable⟩).columns) :
      (∃ x, runQuery db (SQL.Query.Select table cols none none) = Except.ok (x, db) ∧ x ≠ []) ↔
      (db.getTable ⟨table, hTable⟩).data ≠ [] := by
  have hQ : runQuery db (SQL.Query.Select table cols none none) =
      Except.ok (runSelect db table hTable cols hNodup hCols none rfl none rfl) := by
    simp only [runQuery, dif_pos hTable, dif_pos hNodup, dif_pos hCols,
      dif_pos (c := True) trivial]
  constructor
  · rintro ⟨x, hx, hxne⟩
    intro hdata
    apply hxne
    rw [hQ] at hx
    have hx1 := (Prod.mk.inj (Except.ok.inj hx)).1
    show x = []
    rw [← hx1]
    show (db.getTable ⟨table, hTable⟩).data.map _ = []
    rw [hdata]; rfl
  · intro hdata
    refine ⟨_, hQ, ?_⟩
    show (db.getTable ⟨table, hTable⟩).data.map _ ≠ []
    intro h
    exact hdata (List.map_eq_nil_iff.mp h)


/-- A well-formed SELECT query with a WHERE clause will return a non-empty result if and only if the WHERE clause filters to a non-empty set of rows. -/
theorem select_where_nonempty_iff (db : RelationalDatabase) (table : String) (hTable : table ∈ db.tables) (cols : List String)
    (hNodup : cols.Nodup) (hCols : cols.toFinset ⊆ (db.getTable ⟨table, hTable⟩).columns)
    (w : SQL.Where) (hW : w.well_formed (db.getTable ⟨table, hTable⟩) = true) :
      (∃ x, runQuery db (SQL.Query.Select table cols (some w) none) = Except.ok (x, db) ∧ x ≠ []) ↔
      runWhere w (db.getTable ⟨table, hTable⟩) ≠ []:= by
  have hQ : runQuery db (SQL.Query.Select table cols (some w) none) =
      Except.ok (runSelect db table hTable cols hNodup hCols (some w) hW none rfl) := by
    simp only [runQuery, dif_pos hTable, dif_pos hNodup, dif_pos hCols, dif_pos hW,
      dif_pos (c := True) trivial]
  constructor
  · rintro ⟨x, hx, hxne⟩
    intro hdata
    apply hxne
    rw [hQ] at hx
    have hx1 := (Prod.mk.inj (Except.ok.inj hx)).1
    show x = []
    rw [← hx1]
    show (runWhere w (db.getTable ⟨table, hTable⟩)).map _ = []
    rw [hdata]; rfl
  · intro hdata
    refine ⟨_, hQ, ?_⟩
    show (runWhere w (db.getTable ⟨table, hTable⟩)).map _ ≠ []
    intro h
    exact hdata (List.map_eq_nil_iff.mp h)



end RelationalDatabase




/- Bit of testing -/
-- open RelationalDatabase
-- #eval do
--   (pure () : IO Unit)
--   let table := Table.empty [("id", .INT), ("name", .STRING)]
--   let db := RelationalDatabase.ofList [("users", table)]

--   println! s!"{db}\n\n"

--   let insertQ := SQL.Query.Insert "users" [("id", .IntVal 1), ("name", .StringVal "Alice")]
--   let db := match runQuery db insertQ with
--     | Except.ok (_, newDb) => newDb
--     | Except.error err => panic! s!"Error running query: {err}"
--   println! s!"{db}\n\n"

--   let insertQ2 := SQL.Query.Insert "users" [("id", .IntVal 2), ("name", .StringVal "Bob")]
--   let db := match runQuery db insertQ2 with
--     | Except.ok (_, newDb) => newDb
--     | Except.error err => panic! s!"Error running query: {err}"
--   println! s!"{db}\n\n"


--   let selectQ := SQL.Query.Select "users" ["id", "name"] (some (SQL.Where.Equal "id" (.IntVal 1))) none
--   match runQuery db selectQ with
--   | Except.ok (results, _) =>
--     println! s!"Query results: {results}"
--   | Except.error err =>
--     println! s!"Error running query: {err}"


--   let selectQ2 := SQL.Query.Select "users" ["name"] none none
--   match runQuery db selectQ2 with
--   | Except.ok (results, _) =>
--     println! s!"Query results: {results}"
--   | Except.error err =>
--     println! s!"Error running query: {err}"
