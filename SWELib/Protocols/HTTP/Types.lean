import SWELib.Utils

/- NOTE - NO OBS-TEXT SUPPORT: RFC 7230 Section 3.2.4, "Newly defined
   header fields SHOULD limit their field values to US-ASCII octets. A
   recipient SHOULD treat other octets in field content (obs-text) as
   opaque data." Field values and reason phrases here are restricted accordingly. -/

namespace HTTP

/- TOKENS: RFC 7230 Section 3.2.6 -/

def isValidTokenChar (c : Char) : Bool :=
  let n := c.val.toNat
  (n ≥ 0x41 && n ≤ 0x5A) ||  -- this is A-Z
  (n ≥ 0x61 && n ≤ 0x7A) ||  -- this is a-z
  (n ≥ 0x30 && n ≤ 0x39) ||  -- this is 0-9
  "!#$%&'*+-.^_`|~".contains c -- remaining valid chars

def isValidToken (s : String) : Bool :=
  !s.isEmpty && listAll s.toList isValidTokenChar

def Token := {s : String // isValidToken s = true}
deriving Repr

instance : Inhabited Token :=
  ⟨⟨"GET", by decide⟩⟩

namespace Token

def mk? (s : String) : Option Token :=
  if h : isValidToken s = true then some ⟨s, h⟩ else none

end Token

/- PROTOCOL VERSIONING : RFC 7230 Section 2.6 -/

def isValidVersion (s : String) : Bool :=
  match s.toList with
  | ['H', 'T', 'T', 'P', '/', major, '.', minor] => isAsciiDigit major && isAsciiDigit minor
  | _ => false

def Version := {s : String // isValidVersion s = true}
deriving Repr

instance : Inhabited Version :=
  ⟨⟨"HTTP/1.1", by decide⟩⟩

namespace Version

def mk? (s : String) : Option Version :=
  if h : isValidVersion s = true then some ⟨s, h⟩ else none

end Version

/- FIELD VALUES: RFC 9110 Section 5.5
   field-value    = *field-content
   field-content  = field-vchar [ 1*( SP / HTAB / field-vchar ) field-vchar]
   field-vchar    = VCHAR / obs-text (see line 3)
   obs-text       = %x80-FF -/

def isValidFieldValueChar (c : Char) : Bool :=
  isVChar c || c == ' ' || c == '\t'

def isValidFieldValue (s : String) : Bool :=
  listAll s.toList isValidFieldValueChar &&
  (s.isEmpty || (isVChar s.front && isVChar s.back))

def FieldValue := {s : String // isValidFieldValue s = true}
deriving Repr

instance : Inhabited FieldValue :=
  ⟨⟨"", by decide⟩⟩

namespace FieldValue

def mk? (s : String) : Option FieldValue :=
  if h : isValidFieldValue s = true then some ⟨s, h⟩ else none

end FieldValue

structure Header where
  name  : Token
  value : FieldValue
deriving Inhabited, Repr

/- STATUS LINE: RFC 7230 Section 3.1.2
   status-line   = HTTP-version SP status-code SP reason-phrase CRLF
   status-code   = 3DIGIT
   reason-phrase = *( HTAB / SP / VCHAR / obs-text ) (see line 3) -/

def StatusCode := {n : Nat // n < 1000}
deriving Repr

instance : Inhabited StatusCode :=
  ⟨⟨200, by decide⟩⟩

namespace StatusCode

def mk? (n : Nat) : Option StatusCode :=
  if h : n < 1000 then some ⟨n, h⟩ else none

end StatusCode

def isValidReasonPhraseChar (c : Char) : Bool :=
  c == ' ' || c == '\t' || isVChar c

def isValidReasonPhrase (s : String) : Bool :=
  listAll s.toList isValidReasonPhraseChar

def ReasonPhrase := {s : String // isValidReasonPhrase s = true}
deriving Repr

instance : Inhabited ReasonPhrase :=
  ⟨⟨"OK", by decide⟩⟩

namespace ReasonPhrase

def mk? (s : String) : Option ReasonPhrase :=
  if h : isValidReasonPhrase s = true then some ⟨s, h⟩ else none

end ReasonPhrase

structure StatusLine where
  version      : Version
  statusCode   : StatusCode
  reasonPhrase : ReasonPhrase
deriving Inhabited, Repr

/- DATES: RFC 7231 Section 7.1.1.1 -/

def Month := {n : Nat // 1 ≤ n ∧ n ≤ 12}
deriving Repr
def Day   := {n : Nat // 1 ≤ n ∧ n ≤ 31} -- TODO: DISALLOW ILLEGAL DATES
deriving Repr
def Hour  := {n : Nat // n < 24}
deriving Repr
def Min   := {n : Nat // n < 60}
deriving Repr
def Sec   := {n : Nat // n < 60}
deriving Repr

instance : Inhabited Month := ⟨⟨1, by decide⟩⟩
instance : Inhabited Day   := ⟨⟨1, by decide⟩⟩
instance : Inhabited Hour  := ⟨⟨0, by decide⟩⟩
instance : Inhabited Min   := ⟨⟨0, by decide⟩⟩
instance : Inhabited Sec   := ⟨⟨0, by decide⟩⟩

structure DateTime where
  year   : Nat
  month  : Month
  day    : Day
  hour   : Hour
  minute : Min
  second : Sec
deriving Inhabited, Repr

/- MEDIA TYPE: RFC 7231 Section 3.1.1.1 -/

structure MediaType where
  type       : Token
  subtype    : Token
  parameters : List (Token × Token)
deriving Inhabited, Repr

/- TODO: Language Tags, https://datatracker.ietf.org/doc/html/rfc5646 -/

/- SCHEME: RFC 3986 Section 3.1
   scheme = ALPHA *( ALPHA / DIGIT / "+" / "-" / "." )
   Must start with a letter; remaining characters may also include
   "+", "-", and ".". -/

def isValidScheme (s : String) : Bool :=
  match s.toList with
  | [] => false
  | c :: cs =>
    isAsciiAlpha c &&
    List.all cs (fun c => isAsciiAlpha c || isAsciiDigit c || c == '+' || c == '-' || c == '.')

def Scheme := {s : String // isValidScheme s = true}
deriving Repr

instance : Inhabited Scheme :=
  ⟨⟨"http", by decide⟩⟩

namespace Scheme

def mk? (s : String) : Option Scheme :=
  if h : isValidScheme s = true then some ⟨s, h⟩ else none

end Scheme

/- HOST: RFC 3986 Section 3.2.2
   host = IP-literal / IPv4address / reg-name
   TODO: IP-literal (IPv6address / IPvFuture)
   TODO: reg-name

   dec-octet   = DIGIT                 ; 0-9
               / %x31-39 DIGIT         ; 10-99
               / "1" 2DIGIT            ; 100-199
               / "2" %x30-34 DIGIT     ; 200-249
               / "25" %x30-35          ; 250-255
   IPv4address = dec-octet "." dec-octet "." dec-octet "." dec-octet -/

def isDecOctet (s : String) : Bool :=
  match s.toList with
  | [d] => isAsciiDigit d
  | [d1, d2] =>
    let n1 := d1.val.toNat
    (n1 ≥ 0x31 && n1 ≤ 0x39) && isAsciiDigit d2
  | ['1', d2, d3] => isAsciiDigit d2 && isAsciiDigit d3
  | ['2', '5', d3] =>
    let n3 := d3.val.toNat
    n3 ≥ 0x30 && n3 ≤ 0x35
  | ['2', d2, d3] =>
    let n2 := d2.val.toNat
    (n2 ≥ 0x30 && n2 ≤ 0x34) && isAsciiDigit d3
  | _ => false

def isValidIPv4Address (s : String) : Bool :=
  match s.splitOn "." with
  | [a, b, c, d] => isDecOctet a && isDecOctet b && isDecOctet c && isDecOctet d
  | _ => false

def isValidHost (s : String) : Bool :=
  isValidIPv4Address s || true -- TODO: "true" is standin for IP-literal and reg-name

def Host := {s : String // isValidHost s = true}
deriving Repr

instance : Inhabited Host :=
  ⟨⟨"example.com", by native_decide⟩⟩ /- isValidIPv4Address uses String.splitOn -/

namespace Host

def mk? (s : String) : Option Host :=
  if h : isValidHost s = true then some ⟨s, h⟩ else none

end Host

/- PORT: RFC 3986 Section 3.2.3
   They will be treated as nats.
   Since it is valid to leave out the port (as it'll default to 80) -/

/- PATH: RFC 3986 Section 3.3
   They will be treated as String Lists.
   While certain characters like ?, #, and / are not allowed, their values
   can still be percent-encoded: RFC 3986 Section 2.2. This is a trend and
   motivates very simple designs (here, in HOST, etc). -/

/- QUERY: RFC 3986 Section 3.4
   They will be treated as Option Strings.
   This field is present if the symbol ? is present. -/

/- REQUEST TARGETS: RFC 7230 Section 5.3 -/

inductive Target where
  | origin    (path : List String) (query : Option String) : Target
  | absolute  (scheme : Scheme) (host : Host) (port : Nat := 80) (path : List String) (query : Option String) : Target
  | authority (host : Host) (port : Nat := 80) : Target
  | asterisk  : Target
deriving Inhabited, Repr

/- REQUEST LINE: RFC 7230 Section 3.1.1
   request-line = method SP request-target SP HTTP-version CRLF
   method       = token -/

structure RequestLine where
  method  : Token
  target  : Target
  version : Version
deriving Inhabited, Repr

/- MESSAGE BODY: RFC 7230 Section 3.3
   message-body = *OCTET
   TODO (Section 3.3.3): 7-step procedure for determining message body length
   Reasoning for ByteArray over String with isOctet checks: Body should be
   allowed to contain non-UTF-8 data, which Strings cannot hold. -/

def Body := ByteArray
deriving Inhabited
deriving instance Repr for ByteArray
instance : Repr Body := inferInstanceAs (Repr ByteArray)


end HTTP
