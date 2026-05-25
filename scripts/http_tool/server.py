#!/usr/bin/env python3
"""Minimal STDIN-driven HTTP server.

For every incoming request it prints a single JSON line to STDOUT:

    {"method": ..., "target": ..., "version": ..., "headers": {...}, "body": ...}

It then blocks waiting for one response line on STDIN. The line may be
either a JSON object (matching SWELib's `ToJson HTTP.Response`)::

    {"version":"HTTP/1.1","status":200,"reason":"OK","headers":{"Content-Type":"text/plain"},"body":"hi"}

or the legacy semicolon form `version;code;reason;headers;body`, where
`headers` is a comma-separated list of `Name: Value` pairs::

    HTTP/1.1;200;OK;Content-Type: text/plain,X-Demo: 1;hello world

Usage:
    python3 server.py [port]            # interactive, you type responses
    python3 server.py 8000 < replies    # feed canned responses
"""

import json
import socket
import sys


def recv_request(conn):
    """Read one HTTP/1.x request from `conn`. Returns dict or None on EOF."""
    buf = b""
    while b"\r\n\r\n" not in buf:
        chunk = conn.recv(4096)
        if not chunk:
            if not buf:
                return None
            break
        buf += chunk

    head, _, rest = buf.partition(b"\r\n\r\n")
    lines = head.split(b"\r\n")
    request_line = lines[0].decode("latin-1")
    method, target, version = request_line.split(" ", 2)

    headers = {}
    for line in lines[1:]:
        if not line:
            continue
        name, _, value = line.decode("latin-1").partition(":")
        headers[name.strip()] = value.strip()

    body = rest
    length = int(headers.get("Content-Length", 0) or 0)
    while len(body) < length:
        chunk = conn.recv(4096)
        if not chunk:
            break
        body += chunk

    return {
        "method": method,
        "target": target,
        "version": version,
        "headers": headers,
        "body": body.decode("utf-8", "replace"),
    }


def build_response(spec):
    """Turn a response line into raw HTTP bytes.

    Accepts either a JSON object (as emitted by SWELib's `ToJson
    HTTP.Response`)::

        {"version": "HTTP/1.1", "status": 200, "reason": "OK",
         "headers": {"Content-Type": "text/plain"}, "body": "hi"}

    or the legacy `version;code;reason;headers;body` semicolon form.
    """
    spec = spec.strip()

    if spec.startswith("{"):
        obj = json.loads(spec)
        version = str(obj.get("version", "HTTP/1.1"))
        code = str(obj.get("status", obj.get("statusCode", 200)))
        reason = str(obj.get("reason", obj.get("reasonPhrase", "")))
        body = str(obj.get("body", ""))
        headers = {str(k): str(v) for k, v in (obj.get("headers") or {}).items()}
    else:
        parts = spec.split(";")
        while len(parts) < 5:
            parts.append("")
        version, code, reason, header_field, body = (p.strip() for p in parts[:5])

        headers = {}
        if header_field:
            for item in header_field.split(","):
                if ":" not in item:
                    continue
                name, _, value = item.partition(":")
                headers[name.strip()] = value.strip()

    body_bytes = body.encode("utf-8")
    headers.setdefault("Content-Length", str(len(body_bytes)))
    headers.setdefault("Connection", "close")

    head = f"{version} {code} {reason}\r\n"
    head += "".join(f"{k}: {v}\r\n" for k, v in headers.items())
    head += "\r\n"
    return head.encode("latin-1") + body_bytes


def main():
    port = int(sys.argv[1]) if len(sys.argv) > 1 else 8000

    srv = socket.socket(socket.AF_INET, socket.SOCK_STREAM)
    srv.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
    srv.bind(("127.0.0.1", port))
    srv.listen(16)
    # print(f"# listening on http://127.0.0.1:{port}", file=sys.stderr, flush=True)

    while True:
        conn, _ = srv.accept()
        try:
            req = recv_request(conn)
            if req is None:
                continue

            print(json.dumps(req), flush=True)

            spec = sys.stdin.readline()
            if not spec:  # STDIN closed: send a default 200 and stop
                conn.sendall(build_response("HTTP/1.1;200;OK;;"))
                break

            conn.sendall(build_response(spec.rstrip("\n")))
        finally:
            conn.close()


if __name__ == "__main__":
    try:
        main()
    except KeyboardInterrupt:
        pass
