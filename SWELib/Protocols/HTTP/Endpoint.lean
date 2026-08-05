import SWELib.Protocols.HTTP.Types
import SWELib.Protocols.HTTP.HTTP

namespace HTTP

/- Common Status Lines -/

def statusLine200 : StatusLine :=
  { version := ⟨"HTTP/1.1", by decide⟩
    statusCode := ⟨200, by decide⟩
    reasonPhrase := ⟨"OK", by decide⟩ }

def statusLine404 : StatusLine :=
  { version := ⟨"HTTP/1.1", by decide⟩
    statusCode := ⟨404, by decide⟩
    reasonPhrase := ⟨"Not Found", by decide⟩ }

def statusLine400 : StatusLine :=
  { version := ⟨"HTTP/1.1", by decide⟩
    statusCode := ⟨400, by decide⟩
    reasonPhrase := ⟨"Bad Request", by decide⟩ }

def statusLine500 : StatusLine :=
  { version := ⟨"HTTP/1.1", by decide⟩
    statusCode := ⟨500, by decide⟩
    reasonPhrase := ⟨"Internal Server Error", by decide⟩ }

/- DECODABLE / ENCODABLE
   Typeclasses for converting between Body and a Lean type.
   - Decodable α : knows how to turn Body into an α (may fail)
   - Encodable β : knows how to turn β into a Body
   Common instances below -/

class Decodable (α : Type) where
  decode : Body → Except String α

class Encodable (α : Type) where
  encode : α → Body

instance : Decodable Nat where
  decode := fun body =>
    match String.fromUTF8? body with
    | none   => Except.error "body is not valid UTF-8 text"
    | some s =>
      match s.toNat? with
      | none   => Except.error "body is not a valid number"
      | some n => Except.ok n

instance : Decodable String where
  decode := fun body =>
    match String.fromUTF8? body with
    | none   => Except.error "body is not valid UTF-8 text"
    | some s => Except.ok s

instance : Encodable Nat where
  encode := fun n => (toString n).toUTF8

instance : Encodable String where
  encode := fun s => s.toUTF8

/- ENDPOINT
   A single route: which requests it handles, and how to turn a request
   body into a response body, possibly updating server state.

   σ       : the server's state type (Unit is used for stateless endpoints)
   α       : this endpoint's input type (what the body decodes to)
   β       : this endpoint's output type (what handle produces)
   DecodableInstance : Decodable instance for α, found automatically
   EncodableInstance : Encodable instance for β, found automatically
   path    : the request path this endpoint matches
   method  : the request method this endpoint matches
   handle  : the user-specified function, α -> σ -> Except String (β × σ)
             reads from/writes to state; stateless endpoints pass
             state through unchanged.
             Unlike decode (which only ever sees the request body, and so can
             only reject malformed *input*), handle has access to σ and can
             therefore reject a well-formed request that is invalid *given
             the current state* — e.g. a DB query that fails because a row
             doesn't exist. Except.error here means "I have state access and
             I'm telling you this legitimately can't be done"; Except.error
             from decode means "this never even looked like valid input." -/

structure Endpoint (σ : Type) where
  {α β : Type}
  [DecodableInstance : Decodable α]
  [EncodableInstance : Encodable β]
  path   : List String
  method : Token
  handle : α → σ → Except String (β × σ)

/- MATCHING -/

def extractPathFromTarget (t : Target) : Option (List String) :=
  match t with
  | Target.origin path _         => some path
  | Target.absolute _ _ _ path _ => some path
  | _                            => none

def isMatch {σ : Type} (e : Endpoint σ) (line : RequestLine) : Bool :=
  match extractPathFromTarget line.target with
  | none      => false
  | some path => (e.method.val = line.method.val) && (e.path = path)

def findMatch {σ : Type} (endpoints : List (Endpoint σ)) (line : RequestLine) : Option (Endpoint σ) :=
  match endpoints with
  | []        => none
  | e :: rest => if isMatch e line then some e else findMatch rest line

/- DISPATCH: Search for a match, case on result:
   no endpoint matches the request line            -> 404, state unchanged
   endpoint matches, but decode fails on the body  -> 400, state unchanged
   endpoint matches, decode succeeds, handle fails -> 500, state unchanged
   endpoint matches, decode succeeds, handle ok    -> 200, handle's new state

   The handle-fails case is new: previously handle couldn't fail at all, so a
   business-logic/state-dependent failure (e.g. a SQL query erroring) was
   silently swallowed by the caller and reported as a 200 anyway. Now dispatch
   sees the Except itself, so on failure it reports 500 and — just as
   importantly — discards whatever (possibly-partial) state handle might have
   computed, keeping the *old* `state` instead. Handle failure can never
   corrupt state; it's all-or-nothing by construction. -/

def dispatch {σ : Type} (endpoints : List (Endpoint σ)) (req : Request) (state : σ) : Response × σ :=
  match findMatch endpoints req.line with
  | none   =>
    ({ line := statusLine404, headers := [], body := ByteArray.empty }, state)
  | some e =>
    match e.DecodableInstance.decode req.body with
    | Except.error msg =>
      ({ line := statusLine400, headers := [], body := msg.toUTF8 }, state)
    | Except.ok input =>
      match e.handle input state with
      | Except.error msg =>
        ({ line := statusLine500, headers := [], body := msg.toUTF8 }, state)
      | Except.ok (output, newState) =>
        ({ line := statusLine200, headers := [], body := e.EncodableInstance.encode output }, newState)

/- EXAMPLE ENDPOINTS (stateless, σ = Unit) -/

def doubleEndpoint : Endpoint Unit where
  path   := ["double"]
  method := ⟨"POST", by decide⟩
  handle := fun (n : Nat) () => Except.ok (n * 2, ())

def wordCountEndpoint : Endpoint Unit where
  path   := ["wordcount"]
  method := ⟨"POST", by decide⟩
  handle := fun (s : String) () => Except.ok ((s.splitOn " ").length, ())

def exampleEndpoints : List (Endpoint Unit) :=
  [doubleEndpoint, wordCountEndpoint]

/- test: should work -/
def testRequest : Request :=
  { line := { method  := ⟨"POST", by decide⟩
              target  := Target.origin ["double"] none
              version := ⟨"HTTP/1.1", by decide⟩ }
    headers := []
    body    := "21".toUTF8 }

#eval dispatch exampleEndpoints testRequest ()
-- #[52, 50] <-> "42"

/- test: should fail on decode -/
def testRequestBadBody : Request :=
  { line := { method  := ⟨"POST", by decide⟩
              target  := Target.origin ["double"] none
              version := ⟨"HTTP/1.1", by decide⟩ }
    headers := []
    body    := "not a number".toUTF8 }

#eval dispatch exampleEndpoints testRequestBadBody ()

/- test: should fail on findMatch -/
def testRequestUnknownPath : Request :=
  { line := { method  := ⟨"POST", by decide⟩
              target  := Target.origin ["nonexistent"] none
              version := ⟨"HTTP/1.1", by decide⟩ }
    headers := []
    body    := "21".toUTF8 }

#eval dispatch exampleEndpoints testRequestUnknownPath ()

end HTTP
