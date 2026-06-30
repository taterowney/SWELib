import Lean
import Qq.Macro
import DSLean

open Qq Lean Meta Elab

instance [Ord α] : Ord (Option α) where
  compare
    | none, none => Ordering.eq
    | none, some _ => Ordering.lt
    | some _, none => Ordering.gt
    | some x, some y => compare x y

instance [Ord α] (p : α → Prop) : Ord {x : α // p x} where
  compare a b := compare a.val b.val

instance [Repr α] (p : α → Prop) : Repr {x : α // p x} where
  reprPrec s n := reprPrec s.val n

-- RFC 5234 Appendix B.1
def isVChar (c : Char) : Bool :=
  let n := c.val.toNat
  n ≥ 0x21 && n ≤ 0x7E


-- RFC 5234 Appendix B.1: DIGIT = %x30-39
def isAsciiDigit (c : Char) : Bool :=
  let n := c.val.toNat
  n ≥ 0x30 && n ≤ 0x39

-- RFC 5234 Appendix B.1: ALPHA = %x41-5A / %x61-7A
def isAsciiAlpha (c : Char) : Bool :=
  let n := c.val.toNat
  (n ≥ 0x41 && n ≤ 0x5A) || (n ≥ 0x61 && n ≤ 0x7A)

/- can we stop the reign of native_decide -/
def listAll : List α → (α → Bool) → Bool
  | [], _ => true
  | x :: xs, p => p x && listAll xs p

namespace SWELib

/-- Recursively collect every constant transitively referenced by `n`
(via its type *and*, when available, its value/body). -/
partial def collectUsedConstantsAux (n : Name) (acc : NameSet) : CoreM NameSet := do
  if acc.contains n then return acc
  let env ← getEnv
  match env.find? n with
  | none    => return acc.insert n
  | some ci =>
    let mut acc := acc.insert n
    for c in ci.type.getUsedConstantsAsSet do
      acc ← collectUsedConstantsAux c acc
    if let some val := ci.value? then
      for c in val.getUsedConstantsAsSet do
        acc ← collectUsedConstantsAux c acc
    return acc

/-- All constants transitively used (in type or value) by `root`. -/
def collectUsedConstants (root : Name) : CoreM NameSet :=
  collectUsedConstantsAux root {}


/-- Walk the transitive set of constants used by `root` and accumulate
the names of every `@[csimp]` theorem in the environment whose statement
mentions one of those constants. -/
def collectRelevantCSimpTheorems (root : Name) : CoreM (Array Name) := do
  let used ← collectUsedConstants root
  let env ← getEnv
  let state := Lean.Compiler.CSimp.ext.getState env
  -- Materialize the staged set of csimp theorem names as an array.
  let thmNames : Array Name :=
    state.thmNames.fold (init := #[]) (fun acc n => acc.push n)
  let mut csimps : Array Name := #[]
  for thmName in thmNames do
    if let some ci := env.find? thmName then
      let mentioned := ci.type.getUsedConstantsAsSet
      if used.any (fun u => mentioned.contains u) then
        csimps := csimps.push thmName
  let withdups ← csimps.mapM (fun n => collectAxioms n)
  let mut res := #[]
  for ax in withdups.flatten do
    if ax ∉ res then
      res := res.push ax
  return res


elab "#print" "compiler" "axioms" c:ident : command => do
  let thms ← Command.liftCoreM <| collectRelevantCSimpTheorems c.getId
  IO.println s!"@[csimp] axioms used in {c.getId}:\n"
  for thm in thms do
    if thm ∉ [``Quot.sound, ``propext, ``Classical.choice, ``lcProof] then
      IO.println s!"{thm}"

end SWELib
