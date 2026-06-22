/- simplified representation of XML -/

import Lean.Data.RBMap
import SWELib.Protocols.XML.String
import SWELib.Utils

namespace XML
open XML


/- These should be in String.lean .... curious! -/

instance : Inhabited XML.String :=
  ⟨⟨"a", by native_decide⟩⟩

instance : Repr XML.String where
  reprPrec s n := reprPrec s.val n

instance : Ord XML.String where
  compare a b := compare a.val b.val

/- ............................................ -/

structure Name where
  namespaceURI : Option String
  localName : String
deriving Inhabited, Repr


/- compare function, used for red black tree that stores "attributes" -/
/- The noteq case is arbitrary. It only matters that Name.cmp correctly returns when the names are equal. -/
def Name.cmp (a b : Name) : Ordering :=
  match compare a.namespaceURI b.namespaceURI with
  | Ordering.eq =>
    compare a.localName b.localName
  | noteq => noteq

/- Used over a list to store attributes since these are non-ordered, no duplicates. -/
/- Used over finset so we wouldn't have to supply proof arguments -/
def AttributeSet : Type := Lean.RBMap Name String Name.cmp
deriving Inhabited, Repr

/- PITarget names cannot be variations of XML. Use root to specify the top level String, not XML.String -/
def PITarget.isReserved (s : _root_.String) : Bool :=
  s.toLower == "xml"

/- A subtype of XML string satisfying s is not reserved -/
def PITarget := {s : XML.String // ¬ PITarget.isReserved s.val = true}
deriving Repr
instance : Inhabited XML.PITarget :=
  ⟨⟨(default : XML.String), by native_decide⟩⟩

namespace PITarget

def mk? (s : XML.String) : Option PITarget :=
  if h : isReserved s.val = true then none else some ⟨s, h⟩

end PITarget

/- Modeling the core tree structure. Leaves are just the innermost text within a tag. -/
/- Branches have tags, potential attributes and potential children. -/
inductive Node where
  | LEAF (text : String) : Node
  | BRANCH (tagName : Name) (attributes : AttributeSet) (children : List Node) : Node
  | PI (target : PITarget) (data : String) : Node
deriving Inhabited, Repr

/- This forces an XML file to have a root node. It is possible to build illegal files otherwise. -/
structure Document where
  rootName : Name
  rootAttributes : AttributeSet
  rootChildren : List Node
deriving Inhabited, Repr

def Node.toText : Node → Option String
  | Node.LEAF text => some text
  | _ => none

def Node.toBranch : Node → Option (Name × AttributeSet × List Node)
  | Node.BRANCH name attr children => some (name, attr, children)
  | _ => none

def Node.toPI : Node → Option (PITarget × String)
  | Node.PI target data => some (target, data)
  | _ => none

end XML
