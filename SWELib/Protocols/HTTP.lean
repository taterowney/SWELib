/- Describes (a super oversimplified representation of) the HTTP protocol, including methods, requests, and responses. -/


namespace POST

/-- A POST request, including the target URL, HTTP version, headers, and body. -/
structure Request where
  target : String
  HTTPversion : String
  headers : List (String × String)
  body : String
deriving Inhabited, Repr

end POST


namespace GET

/-- URL representation of a GET request -/
def URLrepr (target : String) (headers : List (String × String)) : String :=
  target ++ "?" ++ String.intercalate "&" (headers.map (fun (k, v) => k ++ "=" ++ v))

/-- A GET request, including the target URL, HTTP version, headers, and a proof that the URL length is less than the max 2048 characters. -/
structure Request where
  target : String
  HTTPversion : String
  headers : List (String × String)
  hlength : (URLrepr target headers).length < 2048 := by decide
deriving Repr

def Request.URLrepr (req : Request) : String :=
  GET.URLrepr req.target req.headers

end GET

namespace OPTIONS

structure Request where
  target : String
  HTTPversion : String
  headers : List (String × String)
deriving Inhabited, Repr

end OPTIONS


namespace HTTP

/-- An HTTP request, which can be either a GET or POST request (for now) -/
inductive Request where
  | GET : GET.Request → Request
  | POST : POST.Request → Request
  | OPTIONS : OPTIONS.Request → Request
  -- TODO: the rest of them
deriving Inhabited, Repr

def Request.toPOST : Request → Option POST.Request
  | Request.POST postReq => some postReq
  | _ => none

def Request.toGET : Request → Option GET.Request
  | Request.GET getReq => some getReq
  | _ => none

def Request.toOPTIONS : Request → Option OPTIONS.Request
  | Request.OPTIONS optionsReq => some optionsReq
  | _ => none

/-- An HTTP response, including the HTTP version, status code, reason phrase, headers, and body. -/
structure Response where
  HTTPversion : String
  statusCode : Nat
  reasonPhrase : String
  headers : List (String × String)
  body : String
deriving Inhabited, Repr

instance : ToString Response := ⟨fun r => s!"HTTP Version: {r.HTTPversion}\nStatus Code: {r.statusCode}\nReason Phrase: {r.reasonPhrase}\nHeaders: {r.headers}\nBody: {r.body}"⟩



set_option genSizeOfSpec false in
structure RequestStream where
  next? : Unit → Option (Request × RequestStream)
deriving Inhabited

instance : Std.Stream RequestStream Request where
  next? := fun s => s.next? ()

opaque receiveRequests : RequestStream := default

opaque sendResponse : Response → Bool := fun _ => true

end HTTP
