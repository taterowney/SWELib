EXPOSED = {}

def expose(fn):
    EXPOSED[fn.__name__] = fn
    return fn