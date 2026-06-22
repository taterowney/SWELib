/- Defines a restricted String type for XML documents -/

namespace XML

/- Input already satisfies Lean's isValidChar. We only specify the extra requirements for XML -/
def isValidChar (c : Char) : Bool :=
  let n := c.val.toNat
  (n == 0x9 || n == 0xA || n == 0xD || n ≥ 0x20) && n ≠ 0xFFFE && n ≠ 0xFFFF

def isValidString (s : _root_.String) : Bool :=
  s.all isValidChar

/- An XML.String is a subtype of a string such that it's XML-valid. -/
def String := {s : _root_.String // isValidString s = true}

namespace String

/- Takes a normal string, either returns an XML string and corresponding proof, or none -/
def mk? (s : _root_.String) : Option XML.String :=
  if h : isValidString s = true then some ⟨s, h⟩ else none

end String

end XML
