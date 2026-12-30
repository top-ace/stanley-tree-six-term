"""Elaborate the referee propositions without the project, then supply all proofs."""
from pathlib import Path
import os
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
LIB = ROOT / ".lake/build/lib/lean"
SRC = ROOT / "VerifyInterface.lean"

def formulas():
    imports = set()
    for d in ("StanleyM3", "Six"):
        for f in (ROOT / d).rglob("*.lean"):
            imports.update(re.findall(r"^(?:public )?import (Mathlib\.\S+|Std)$",
                                      f.read_text(encoding="utf8"), re.M))
    out = ["module", *("public import " + m for m in sorted(imports)),
           "", "@[expose] public section", "noncomputable section",
           "open SimpleGraph Module", "open scoped Classical", "namespace RefereeTypes", ""]
    review = SRC.read_text(encoding="utf8")
    proof = ["import PureTypes", "import VerifyInterface", ""]
    names = []
    pattern = r"(?ms)^theorem (\w+)([^\n]*?) :\n(.*?) := by\n  exact Six\.Review\.[^\n]+\n"
    for match in re.finditer(pattern, review):
        name, params, body = match.groups()
        names.append(name)
        binders = "  ∀"+params+",\n" if params else ""
        binders = re.sub(r"\((hn|hk|hkn) :", r"(_\1 :", binders)
        out += [f"def {name} : Prop :=", binders+body, ""]
        proof.append(f"example : RefereeTypes.{name} := @Referee.{name}")
    if not names or names != re.findall(r"(?m)^theorem (\w+)", review):
        raise ValueError("Incomplete formula extraction")
    out.append("end RefereeTypes")
    return "\n".join(out)+"\n", "\n".join(proof)+"\n", names

def compile_source(args, env, cwd):
    p = subprocess.run(["lean", "-j1", *args], cwd=cwd, env=env, text=True,
                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if p.returncode or p.stdout.strip():
        raise RuntimeError(p.stdout or f"Lean failure {p.returncode}")

def main():
    types, proofs, names = formulas()
    paths = os.environ["LEAN_PATH"].split(os.pathsep)
    if str(LIB) not in paths:
        raise ValueError("Run inside lake env")
    with tempfile.TemporaryDirectory(dir=ROOT / ".lake") as path:
        d = Path(path)
        (d / "PureTypes.lean").write_text(types, encoding="utf8")
        (d / "Recheck.lean").write_text(proofs, encoding="utf8")
        env = dict(os.environ, LEAN_NUM_THREADS="1")
        env["LEAN_PATH"] = os.pathsep.join(p for p in paths if Path(p).resolve() != LIB)
        compile_source(["-o", "PureTypes.olean", "PureTypes.lean"], env, d)
        print("PASS propositions with only standard imports", len(names))
        env["LEAN_PATH"] = os.pathsep.join([path, *paths])
        compile_source(["Recheck.lean"], env, d)
        for name in names:
            print("CHECKED", "Referee."+name)
        print("PASS original proofs at independently elaborated types", len(names))

if __name__ == "__main__":
    main()
