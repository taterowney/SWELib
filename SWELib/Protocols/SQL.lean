/- Representation of Structured Query Language (SQL), used for querying relational databases (defined in `SWELib.Semantics.RelationalDatabase`) -/
import SWELib.Semantics.RelationalDatabase.Basic


namespace SQL
open RelationalDatabase



mutual

/-- Representation of an SQL query. -/
inductive Query where
  | Select (table : String) (columns : List String) (whereClause : Option Where) (orderByClause : Option OrderBy) -- SELECT elements from a table in a database
  | Insert (table : String) (columns_values : List (String × CellValue)) -- INSERT elements into a table
  | Update (table : String) (setClauses : List (String × CellValue)) (whereClause : Option Where) -- UPDATE elements in a table
  | Delete (table : String) (whereClause : Option Where) -- DELETE elements from a table
  | CreateTable (ifNotExists : Bool) (table : String) (columns : List (String × CellType)) -- CREATE a new table with the given columns and types
  | DropTable (ifExists : Bool) (table : String) -- DROP an existing table


/-- WHERE clause (for filtering results of a query) -/
inductive Where  where
  | Equal (column : String) (value : CellValue)
  -- | NotEqual (column : String) (value : CellValue)
  -- | LessThan (column : String) (value : CellValue)
  -- | GreaterThan (column : String) (value : CellValue)
  -- | LessThanOrEqual (column : String) (value : CellValue)
  -- | GreaterThanOrEqual (column : String) (value : CellValue)
  | And (left : Where) (right : Where)
  | Or (left : Where) (right : Where)
  | Not (clause : Where)
  -- TODO: IN, BETWEEN, LIKE


/-- ORDER BY clause (for sorting results of a query) -/
structure OrderBy where
  columns : List String
  order : SortOrder


/-- Sort order for an ORDER BY clause. -/
inductive SortOrder
  | Ascending
  | Descending

end

end SQL
