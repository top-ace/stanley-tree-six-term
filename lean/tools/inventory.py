"""Compare the axiom ledger with source modules, then list explicit theorem sites."""
import collections
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
PAT = re.compile(r"^(?:@\[[^]]+\]\s*)*(?:private\s+|protected\s+)?(?:theorem|lemma)\s+([^\s:(]+)")

def need(flag, detail):
    if not flag:
        raise ValueError(detail)

def main(file):
    ax = Path(file).read_text(encoding="utf8").splitlines()
    names = collections.defaultdict(set)
    modules = {}
    nt = 0
    for line in ax:
        w = line.split("\t")
        if w[0] == "MODULE":
            modules[w[1]] = int(w[2])
        if w[0] == "THM":
            nt += 1
            names[w[1]].add(w[2])
    need(ax[-1].startswith("PASS modules="), "Incomplete audit")
    files = [ROOT / "VerifyInterface.lean", ROOT / "Six.lean"]
    for folder in ["Six", "StanleyM3"]:
        files += list((ROOT / folder).rglob("*.lean"))
    paths = {".".join(f.relative_to(ROOT).with_suffix("").parts): f for f in files}
    need(set(paths) == modules.keys(), set(paths)^modules.keys())
    declarations = []
    counts = collections.Counter()
    sums = []
    lines = 0
    pattern = r"\b(?:sorry|admit|native_decide|sorryAx|axiom|unsafe|extern|implemented_by)\b"
    for module, path in sorted(paths.items()):
        src = path.read_text(encoding="utf8")
        need(not re.search(pattern, src), module)
        text = src.splitlines()
        lines += len(text)
        found = set()
        group = module.split(".")[0]
        for i, line in enumerate(text, 1):
            m = PAT.match(line)
            if not m:
                continue
            candidates = {n for n in names[module] if n == m[1] or n.endswith("."+m[1])}
            need(len(candidates) == 1, (module, i, m[1], candidates))
            name = next(iter(candidates))
            need(name not in found, ("Repeated source name", name))
            found.add(name)
            declarations.append((module, name, i))
        n = len(found)
        counts[group] += n
        sums.append((module, len(text), n, len(names[module]), modules[module]))
    for path in sorted((ROOT/"tools").glob("*.lean")):
        need(not re.search(r"\b(sorry|admit|native_decide|sorryAx)\b",path.read_text()),path.name)
    print("# Theorem index\n")
    print(f"{len(files):,} project modules contain {lines:,} lines of Lean source, including comments")
    print(f"and blanks. There are {len(declarations):,} explicit theorem declarations at the sites below.")
    print(f"The {nt:,} theorem-kind constants in the kernel include generated proofs.")
    print(f"The axiom ledger records all {sum(modules.values()):,} project declarations.")
    print("Verification drivers are separate from these counts.\n")
    print("Explicit theorem counts by source group —", ", ".join(f"{m} {n}" for m,n in sorted(counts.items()))+".\n")
    print("| Module | Lines | Explicit theorems | Kernel theorems | All declarations |")
    print("|---|---:|---:|---:|---:|")
    for m, l, t, c, n in sums:
        print(f"| `{m}` | {l} | {t} | {c} | {n} |")
    current = None
    for m, name, i in declarations:
        if current != m:
            current = m
            target = paths[m].relative_to(ROOT).as_posix()
            print(f"\n## [{m}]({target})\n")
        print(f"- [L{i}]({target}#L{i}) `{name}`")

if __name__ == "__main__":
    main(sys.argv[1])
