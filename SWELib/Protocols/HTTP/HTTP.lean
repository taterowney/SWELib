import SWELib.Protocols.HTTP.Types
import SWELib.Utils

namespace HTTP

/- REQUEST / RESPONSE: RFC 7230 Section 3
   HTTP-message = start-line *( header-field CRLF ) CRLF [ message-body ]
   For requests,  start-line = request-line.
   For responses, start-line = status-line. -/

structure Request where
  line    : RequestLine
  headers : List Header
  body    : Body
deriving Inhabited, Repr

structure Response where
  line    : StatusLine
  headers : List Header
  body    : Body
deriving Inhabited, Repr

/- METHOD / TARGET COMPATIBILITY
   From RFC 7230:
   - CONNECT requests MUST use authority-form. Section 5.3.3
   - OPTIONS requests MAY use asterisk-form, in addition to origin-form /
     absolute-form. Section 5.3.4
   - Every other method (registered or custom/extension) uses origin-form,
     or absolute-form when sent through a proxy. Section 5.3.1 -/

def isValidRequestTarget (line : RequestLine) : Bool :=
  if line.method.val = "CONNECT" then
    match line.target with
    | Target.authority _ _ => true
    | _ => false
  else if line.method.val = "OPTIONS" then
    match line.target with
    | Target.authority _ _ => false
    | _ => true
  else
    match line.target with
    | Target.origin _ _    => true
    | Target.absolute _ _ _ _ _ => true
    | _ => false

def isValidRequest (req : Request) : Bool :=
  isValidRequestTarget req.line

/- STATUS CODE / BODY COMPATIBILITY
   From RFC 7230:
   - 1xx, 204, and 304 responses MUST NOT include a message body. Section 3.3
   - Every other status code may include a body (possibly zero-length).

   TODO: Distinction between no body and zero-length body not made yet. I avoid
   using an Option body, because as mentioned in Types.lean:
   "(Section 3.3.3): 7-step procedure for determining message body length"
   is yet to be implemented and will handle this distinction among others. -/

def isValidResponse (res : Response) : Bool :=
  let code := res.line.statusCode.val
  if (code ≥ 100 && code < 200) || code = 204 || code = 304 then
    res.body.size = 0
  else
    true

set_option genSizeOfSpec false in
structure RequestStream where
  next? : Unit → Option (Request × RequestStream)
deriving Inhabited

instance : Std.Stream RequestStream Request where
  next? := fun s => s.next? ()

opaque receiveRequests : RequestStream := default
opaque sendResponse    : Response → Bool := fun _ => true

end HTTP
