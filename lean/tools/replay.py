"""Replay every project module, including its private constants, in a new process."""
import argparse
from hashlib import sha256
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
LIB = ROOT / ".lake/build/lib/lean"
PARTS = (".olean", ".olean.server", ".olean.private")

def require(test, detail):
    if not test:
        raise RuntimeError(detail)

def digest(path):
    return sha256(path.read_bytes()).hexdigest()

def sources():
    files = [ROOT / "Six.lean", ROOT / "VerifyInterface.lean"]
    for folder in ["StanleyM3", "Six"]:
        files.extend((ROOT / folder).rglob("*.lean"))
    return {".".join(f.relative_to(ROOT).with_suffix("").parts): f for f in sorted(files)}

def artifacts(name):
    return [LIB / (name.replace(".", "/") + s) for s in PARTS]

def exact_view(dest, paths):
    # The checker takes prefixes. Six is the only node with children.
    # Use unchanged copies of the root object and links to its imports.
    for src in artifacts("Six"):
        target = dest / src.name
        shutil.copyfile(src, target)
        require(digest(src) == digest(target), src.name)
    for folder in ("Six", "StanleyM3"):
        (dest / folder).symlink_to(LIB / folder, target_is_directory=True)
    require(paths.count(str(LIB)) == 1, "Run inside lake env")
    return [str(dest) if s == str(LIB) else s for s in paths]

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("checker", choices=["leanchecker", "leanchecker-paranoid"])
    checker = parser.parse_args().checker
    os.chdir(ROOT)
    env = dict(os.environ, LEAN_NUM_THREADS="1")
    paths = env["LEAN_PATH"].split(os.pathsep)
    src = sources()
    require({m for m in src if any(k.startswith(m+".") for k in src)} == {"Six"},
            "Unexpected prefix modules")
    objs = {f for m in src for f in artifacts(m)}
    for ext in PARTS:
        require(set(LIB.rglob("*" + ext)) == {f for f in objs if f.name.endswith(ext)},
                "Unexpected or missing artifacts for " + ext)
    before = {p: digest(p) for p in [*objs, *src.values()]}
    print("Kernel replay using", checker, flush=True)
    print("SHA256 of source, exported, server and private parts in that order")
    print("SHA256 of checker", digest(Path(shutil.which(checker))))
    with tempfile.TemporaryDirectory(dir=ROOT / ".lake") as d:
        view = exact_view(Path(d), paths)
        for m in sorted(src):
            env["LEAN_PATH"] = os.pathsep.join(view if m == "Six" else paths)
            p = subprocess.run([checker, "-v", m], env=env, stdout=subprocess.PIPE,
                               stderr=subprocess.STDOUT, check=False, text=True)
            require(p.returncode == 0 and p.stdout.strip() == "replaying "+m,
                    f"Unexpected replay of {m}, exit {p.returncode}, output {p.stdout!r}")
            print(p.stdout.strip(), *(before[f] for f in [src[m], *artifacts(m)]), flush=True)
    require(all(digest(p) == h for p, h in before.items()), "Inputs changed during replay")
    print(f"PASS checker={checker} modules={len(src)} parts={len(objs)}")

if __name__ == "__main__":
    main()
