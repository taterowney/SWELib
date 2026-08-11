import json
import sys
import exposed_functions
from registry import EXPOSED

# TODO: importing convenience, concurrency

for line in sys.stdin:
    msg = json.loads(line)
    try:
        fn = EXPOSED[msg["function"]]
        result = fn(*msg["args"])
        print(json.dumps({"result": result}), flush=True)
    except Exception as e:
        print(json.dumps({"error": str(e)}), flush=True)