from registry import expose

@expose
def add(a: int, b: int) -> int:
    return a + b