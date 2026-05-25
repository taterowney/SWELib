/- Defines basic structures and operations for relational databases (represented by the `RelationalDatabase` object) -/
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Max
import Mathlib.Data.String.Basic



namespace Finset

/-- Converts a `Finset` to a `List`. The normal `toList` function uses the Axiom of Choice to repeatedly select an element to put at the front of the list. This version is computable and does not rely on the Axiom of Choice by taking a minimal element with respect to an ordering. -/
def toList_computable [LinearOrder α] (s : Finset α) : List α :=
  if h : s.Nonempty then
    let min := s.min' h
    have : (s.erase min).card < s.card := by
      apply Finset.card_erase_lt_of_mem
      exact Finset.min'_mem s h
    min :: (s.erase min).toList_computable
  else
    []
termination_by
  s.card


end Finset



namespace RelationalDatabase

/-- Each cell in a database has a type. -/
inductive CellType where
  | STRING
  | INT
  | BOOL

/-- The value of each cell can be an element of a specific type, or `NULL` (an empty cell) -/
inductive CellValue where
  | StringVal (s : String)
  | IntVal (i : Int)
  | BoolVal (b : Bool)
  | NullVal
deriving DecidableEq

/-- Returns the type of a cell value, or `none` if the value is `NULL`. -/
def CellValue.cellType (cv : CellValue) : Option CellType :=
  match cv with
  | CellValue.StringVal _ => some .STRING
  | CellValue.IntVal _ => some .INT
  | CellValue.BoolVal _ => some .BOOL
  | CellValue.NullVal => none

/-- Checks if a cell value has a specific type. A `NULL` (empty) value is considered to have any type. -/
def CellValue.hasType (cv : CellValue) (t : CellType) : Bool :=
  match cv, t with
  | CellValue.StringVal _, CellType.STRING => True
  | CellValue.IntVal _, CellType.INT => True
  | CellValue.BoolVal _, CellType.BOOL => True
  | CellValue.NullVal, _ => True
  | _, _ => False


def isNumeric (cv : CellValue) :=
  match cv with
  | .IntVal _ => True
  | _ => False


def CellValue.getInt (cv : CellValue) (_h : cv.hasType .INT) : Option Int :=
  match cv with
  | .IntVal i => some i
  | _ => none


def CellValue.getString (cv : CellValue) (_h : cv.hasType .STRING) : Option String :=
  match cv with
  | .StringVal s => some s
  | _ => none


def CellValue.getBool (cv : CellValue) (_h : cv.hasType .BOOL) : Option Bool :=
  match cv with
  | .BoolVal b => some b
  | _ => none


instance : Coe Int CellValue where
  coe i := CellValue.IntVal i

instance : Coe String CellValue where
  coe s := CellValue.StringVal s

instance : Coe Bool CellValue where
  coe b := CellValue.BoolVal b


/-- Ordering on cell values -/
def CellValue.compare (a b : CellValue) (ty : CellType) (ha : a.hasType ty) (hb : b.hasType ty) : Ordering :=
  match ty with
  | .INT =>
    let ai := a.getInt (by assumption)
    let bi := b.getInt (by assumption)
    match ai, bi with
    | some x, some y => if x < y then Ordering.lt else if x > y then Ordering.gt else Ordering.eq
    | none, none => Ordering.eq
    | none, _ => Ordering.lt
    | _, none => Ordering.gt
  | .STRING =>
    let as := a.getString (by assumption)
    let bs := b.getString (by assumption)
    match as, bs with
    | some x, some y => Ord.compare x y
    | none, none => Ordering.eq
    | none, _ => Ordering.lt
    | _, none => Ordering.gt
  | .BOOL =>
    let ab := a.getBool (by assumption)
    let bb := b.getBool (by assumption)
    match ab, bb with
    | some x, some y => Ord.compare x y
    | none, none => Ordering.eq
    | none, _ => Ordering.lt
    | _, none => Ordering.gt


/-- A table of cells in a relational database. -/
structure Table where
  columns : Finset String -- Names of the columns in the table
  columnTypes : {colName : String // colName ∈ columns} → CellType -- Type of each column
  data : List ({colName : String // colName ∈ columns} → CellValue) -- The actual data in the table, represented as a list of rows.
  dataHasTypes : ∀ row ∈ data, ∀ colName, (row colName).hasType (columnTypes colName) -- Proof that all the cells in a column has the correct type according to `columnTypes`

instance : ToString CellValue where
  toString
    | .StringVal s => s
    | .IntVal i => toString i
    | .BoolVal b => toString b
    | .NullVal => "NULL"


/-- Creates an empty table with the specified columns and their types. -/
def Table.empty (cols : List (String × CellType)) : Table :=
  { columns := (cols.map Prod.fst).toFinset
    columnTypes := fun ⟨c, _⟩ =>
      match cols.find? (fun (p : String × CellType) => p.1 == c) with
      | some p => p.2
      | none => CellType.STRING
    data := []
    dataHasTypes := by intro _ h; cases h }

/-- Predicate (decidable, so it can be discharged by `decide`) stating that every value in
`rows` is well-typed with respect to the column types declared in `cols`. Values for columns
not declared in `cols` are ignored (they never end up in the resulting table). -/
def Table.wellTyped (cols : List (String × CellType)) (rows : List (List (String × CellValue))) : Bool :=
  rows.all (fun row => row.all (fun (p : String × CellValue) =>
    match cols.find? (fun (q : String × CellType) => q.1 == p.1) with
    | some q => p.2.hasType q.2
    | none => true))

/-- Creates a table with the given columns and the given rows. Each row is an association list
mapping column names to values; missing columns are filled with `NULL`. The proof that every
value has the correct type is discharged automatically by `decide` for concrete data. -/
def Table.ofData (cols : List (String × CellType)) (rows : List (List (String × CellValue)))
    (hWellTyped : Table.wellTyped cols rows = true := by decide) : Table :=
  { columns := (cols.map Prod.fst).toFinset
    columnTypes := fun ⟨c, _⟩ =>
      match cols.find? (fun (p : String × CellType) => p.1 == c) with
      | some p => p.2
      | none => CellType.STRING
    data := rows.map (fun row => fun ⟨c, _⟩ =>
      match row.find? (fun (q : String × CellValue) => q.1 == c) with
      | some q => q.2
      | none => CellValue.NullVal)
    dataHasTypes := by
      intro fn hfn col
      obtain ⟨c, hc⟩ := col
      obtain ⟨row, hrow, rfl⟩ := List.mem_map.1 hfn
      -- The declared column type for `c` is `cols.find? (·.1 == c)`; since `c ∈ columns`,
      -- this lookup succeeds.
      have hcol_some : ∃ p, cols.find? (fun (p : String × CellType) => p.1 == c) = some p := by
        rcases hfind : cols.find? (fun (p : String × CellType) => p.1 == c) with _ | p
        · exfalso
          have hmem : c ∈ cols.map Prod.fst := List.mem_toFinset.1 hc
          obtain ⟨p, hp, hpeq⟩ := List.mem_map.1 hmem
          have := (List.find?_eq_none.1 hfind) p hp
          simp [hpeq] at this
        · exact ⟨p, rfl⟩
      obtain ⟨pcol, hpcol⟩ := hcol_some
      have hpcol1 : pcol.1 = c := by
        have := List.find?_some hpcol
        simpa using this
      show (match row.find? (fun (q : String × CellValue) => q.1 == c) with
              | some q => q.2
              | none => CellValue.NullVal).hasType
            (match cols.find? (fun (p : String × CellType) => p.1 == c) with
              | some p => p.2
              | none => CellType.STRING) = true
      rw [hpcol]
      rcases hrowf : row.find? (fun (q : String × CellValue) => q.1 == c) with _ | q
      · rfl
      · have hqmem : q ∈ row := List.mem_of_find?_eq_some hrowf
        have hq1 : q.1 = c := by
          have := List.find?_some hrowf
          simpa using this
        have hrowAll := (List.all_eq_true.1 hWellTyped) row hrow
        have hqAll := (List.all_eq_true.1 hrowAll) q hqmem
        have hkey : (fun (s : String × CellType) => s.1 == q.1)
                    = (fun (s : String × CellType) => s.1 == c) := by
          rw [hq1]
        rw [hkey, hpcol] at hqAll
        simpa using hqAll }

def Table.pretty (t : Table) : String :=
  let colNames : List String := t.columns.toList_computable
  let header := String.intercalate " | " colNames
  let typeRow := String.intercalate " | " (colNames.map (fun c =>
    if h : c ∈ t.columns then
      match t.columnTypes ⟨c, h⟩ with
      | .STRING => "STRING"
      | .INT => "INT"
      | .BOOL => "BOOL"
    else "?"))
  let rowStrs := t.data.map (fun row =>
    String.intercalate " | " (colNames.map (fun c =>
      if h : c ∈ t.columns then ToString.toString (row ⟨c, h⟩) else "?")))
  String.intercalate "\n" (header :: typeRow :: rowStrs)

instance : ToString Table := ⟨Table.pretty⟩

end RelationalDatabase


/-- A relational database consisting of multiple tables. -/
structure RelationalDatabase where
  tables : Finset String -- Names of the tables in the database
  getTable : {tableName : String // tableName ∈ tables} → RelationalDatabase.Table -- Map from table names to the tables themselves


namespace RelationalDatabase

/-- Creates a relational database from a list of table names and their corresponding tables. -/
def ofList (tables : List (String × RelationalDatabase.Table)) :
    RelationalDatabase :=
  { tables := (tables.map Prod.fst).toFinset
    getTable := fun ⟨name, _⟩ =>
      match tables.find? (fun (p : String × RelationalDatabase.Table) => p.1 == name) with
      | some p => p.2
      | none => RelationalDatabase.Table.empty [] }

/-- Creates a single-table database with the given columns and rows. The type-correctness
proof obligation is discharged automatically by `decide` for concrete data. -/
def ofTable (tableName : String) (cols : List (String × CellType))
    (rows : List (List (String × CellValue)))
    (hWellTyped : Table.wellTyped cols rows = true := by decide) : RelationalDatabase :=
  RelationalDatabase.ofList [(tableName, Table.ofData cols rows hWellTyped)]

def pretty (db : RelationalDatabase) : String :=
  let names : List String := db.tables.toList_computable
  String.intercalate "\n\n" (names.map (fun n =>
    if h : n ∈ db.tables then
      "Table " ++ n ++ ":\n" ++ (db.getTable ⟨n, h⟩).pretty
    else ""))

instance : Inhabited RelationalDatabase := ⟨RelationalDatabase.ofList []⟩

instance : ToString RelationalDatabase := ⟨RelationalDatabase.pretty⟩

end RelationalDatabase
