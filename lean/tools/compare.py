"""Compare original bytes of two Lake builds. Diagnose path differences separately."""
import collections
import json
from hashlib import sha256
from pathlib import Path
import sys

def labels(root):
    return {p.relative_to(root).as_posix():p for p in root.rglob("*") if p.is_file()}

def main(a,b):
    a,b = a.resolve(),b.resolve()
    if a == b:
        raise ValueError("two distinct build roots required")
    A,B = (labels(r/".lake/build") for r in [a,b])
    if not A or A.keys() != B.keys():
        raise ValueError(("build inputs differ", sorted(A.keys()^B.keys())[:5]))
    counts = collections.Counter()
    mismatches = 0
    for n,f in sorted(A.items()):
        x,y = f.read_bytes(),B[n].read_bytes()
        tag = f.name.split(".",1)[1]
        reason = "identical"
        if x != y:
            left = x.replace(bytes(a),b"<PROJECT>")
            right = y.replace(bytes(b),b"<PROJECT>")
            if left == right:
                reason = "different-project-path"
            elif tag in ("setup.json","trace") and json.loads(left)==json.loads(right):
                reason = "different-project-path-and-json-layout"
            else:
                reason = "other-difference"
            if tag not in ("setup.json","trace") or reason == "other-difference":
                mismatches += 1
        counts[tag,reason] += 1
        print(n,sha256(x).hexdigest(),sha256(y).hexdigest(),reason,sep="\t")
    for (tag,reason),count in sorted(counts.items()):
        print("TOTAL",tag,reason,count,sep="\t")
    if mismatches:
        raise ValueError(("Inspect differing artifacts",mismatches))

if __name__ == "__main__":
    main(Path(sys.argv[1]),Path(sys.argv[2]))
