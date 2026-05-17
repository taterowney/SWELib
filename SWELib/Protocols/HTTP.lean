/- Describes (a super oversimplified representation of) the HTTP protocol, including methods, requests, and responses. -/


namespace POST

/-- A POST request, including the target URL, HTTP version, headers, and body. -/
structure Request where
  target : String
  HTTPversion : String
  headers : List (String × String)
  body : String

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
  hlength : (URLrepr target headers).length < 2048


def Request.URLrepr (req : Request) : String :=
  GET.URLrepr req.target req.headers

end GET


namespace HTTP

/-- An HTTP request, which can be either a GET or POST request (for now) -/
inductive Request where
  | GET : GET.Request → Request
  | POST : POST.Request → Request
  -- TODO: the rest of them

def Request.toPOST : Request → Option POST.Request
  | Request.POST postReq => some postReq
  | _ => none

def Request.toGET : Request → Option GET.Request
  | Request.GET getReq => some getReq
  | _ => none


/-- An HTTP response, including the HTTP version, status code, reason phrase, headers, and body. -/
structure Response where
  HTTPversion : String
  statusCode : Nat
  reasonPhrase : String
  headers : List (String × String)
  body : String

instance : ToString Response := ⟨fun r => s!"HTTP Version: {r.HTTPversion}\nStatus Code: {r.statusCode}\nReason Phrase: {r.reasonPhrase}\nHeaders: {r.headers}\nBody: {r.body}"⟩

end HTTP
