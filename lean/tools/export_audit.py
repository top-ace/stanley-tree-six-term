"""Independently check the root set, proof fields and axioms in a Lean 4 export."""
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import sys

def audit(axioms, export):
    requested = {}
    for s in axioms.read_text(encoding="utf8").splitlines():
        parts = s.split("\t")
        if parts[0] in ("DECL", "THM"):
            requested[parts[2]] = parts[0]
    if not requested:
        raise ValueError("empty audit")
    names = {0: ""}
    constants = {}
    allowed = {"propext", "Quot.sound", "Classical.choice"}
    actual = set()
    digest = sha256()
    def record(obj, kind):
        name = names[obj["name"]]
        if kind == "thm" and not isinstance(obj.get("value"), int):
            raise ValueError("missing proof for " + name)
        if (kind == "def" and obj.get("safety") != "safe") or obj.get("isUnsafe"):
            raise ValueError("unsupported safety tag on " + name)
        if kind == "axiom":
            actual.add(name)
        if name in constants:
            raise ValueError("repeated declaration " + name)
        constants[name] = kind
    with export.open("rb") as f:
        for line in f:
            digest.update(line)
            if line.startswith((b'{"ie":', b'{"il":', b'{"ic":')):
                continue
            obj = json.loads(line)
            if "in" in obj:
                part = obj["str"] if "str" in obj else obj["num"]
                prefix = names[part["pre"]]
                suffix = part["str"] if "str" in part else str(part["i"])
                names[obj["in"]] = (prefix+"." if prefix else "") + suffix
            elif "meta" in obj:
                print(line.decode().strip())
            elif "inductive" in obj:
                for name, entries in obj["inductive"].items():
                    for entry in entries:
                        record(entry, name)
            else:
                for tag in ("axiom", "thm", "def", "opaque", "quot"):
                    if tag in obj:
                        record(obj[tag], tag)
    missing = set(requested) - constants.keys()
    mismatch = {n for n, k in requested.items()
                if (k == "THM") != (constants.get(n) == "thm")}
    print("Export SHA256", digest.hexdigest())
    print("Axioms", sorted(actual))
    print("By declaration kind", sorted(Counter(constants.values()).items()))
    if missing or mismatch or actual != allowed:
        raise ValueError((len(missing), sorted(missing)[:6], len(mismatch), sorted(mismatch)[:6]))
    print("PASS declarations", len(requested), "theorems", list(requested.values()).count("THM"),
          "including all referee roots", len([n for n in requested if n.startswith("Referee.")]))

if __name__ == "__main__":
    audit(Path(sys.argv[1]), Path(sys.argv[2]))
