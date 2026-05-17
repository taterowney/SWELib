import Lean
import Qq.Macro

open Qq Lean Meta Elab


partial def Lean.Expr.printdbg (e : Expr) : String :=
  match e with
  | .const name _ => s!".const {name}"
  | .app f arg =>
    let fStr := f.printdbg
    let argStr := arg.printdbg
    s!".app ({fStr}) ({argStr})"
  | .lam varName varType body _ =>
    let varTypeStr := varType.printdbg
    let bodyStr := body.printdbg
    s!".lam {varName} : ({varTypeStr}), ({bodyStr})"
  | .letE varName varType value body _ =>
    let varTypeStr := varType.printdbg
    let valueStr := value.printdbg
    let bodyStr := body.printdbg
    s!".let {varName} : ({varTypeStr}) := ({valueStr}), ({bodyStr})"
  | .forallE varName varType body _ =>
    let varTypeStr := varType.printdbg
    let bodyStr := body.printdbg
    s!".forall {varName} : ({varTypeStr}), ({bodyStr})"
  | .mdata _ e => e.printdbg
  | .proj _ _ e => e.printdbg
  | .lit l => match l with
    | .natVal n => s!".natVal {n}"
    | .strVal s => s!".strVal {s}"
  | .bvar n => s!".bvar {n}"
  | .fvar id => s!".fvar {id.name}"
  | .mvar id => s!".mvar {id.name}"
  | .sort u => s!".sort {u}"


partial def Lean.Syntax.printdbg (s : Syntax) : String :=
  match s with
  | .node _ kind children =>
    let childStrs := children.map (fun c => c.printdbg)
    s!"({kind} {String.intercalate " " childStrs.toList})"
  | .atom _ str => str
  | .ident _ _ n _ => n.toString
  | .missing => "<missing>"


-- Ignore for now :)

-- def fast (n : Nat) : IO Unit := do
--   IO.println s!"Fast: {n}"

-- def slow (n : Nat) : IO Unit := do
--   IO.println s!"Slow: {n}"
--   IO.sleep 1000

-- axiom slow_eq_fast : slow = fast

-- @[csimp]
-- theorem equivalent : slow = fast := slow_eq_fast

-- #eval do
--   slow 5
