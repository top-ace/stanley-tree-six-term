"""Export every kernel name and check the closure with the external Nanoda checker."""
from pathlib import Path
import json
import tempfile
from hashlib import sha256
import os
import runpy
import shutil
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]

def main(ledger):
    os.chdir(ROOT)
    env = dict(os.environ, LEAN_NUM_THREADS="1")
    roots = [s.split("\t")[2] for s in ledger.read_text(encoding="utf8").splitlines()
             if s.startswith(("THM\t","DECL\t"))]
    for exe in ("leanexport", "nanoda_bin"):
        path = shutil.which(exe)
        if not path:
            raise FileNotFoundError(exe)
        print(exe, "SHA256", sha256(Path(path).read_bytes()).hexdigest())
    with tempfile.TemporaryDirectory(dir=ROOT / ".lake") as d:
        target = Path(d) / "library.ndjson"
        config = Path(d) / "config.json"
        with target.open("wb") as out:
            subprocess.run(["leanexport", "VerifyInterface", "--", *roots],
                           stdout=out, check=True, env=env)
        audit = runpy.run_path(str(ROOT / "tools/export_audit.py"))["audit"]
        audit(ledger, target)
        settings = dict(export_file_path=str(target), use_stdin=False,
                        permitted_axioms=["propext","Classical.choice","Quot.sound"],
                        unpermitted_axiom_hard_error=True, nat_extension=True,
                        string_extension=True, num_threads=1)
        config.write_text(json.dumps(settings), encoding="utf8")
        good = subprocess.run(["nanoda_bin", str(config)], check=True, env=env,
                              text=True, capture_output=True)
        print("Nanoda exit",good.returncode, "stdout",repr(good.stdout),"stderr",repr(good.stderr))
        settings["permitted_axioms"].remove("Classical.choice")
        config.write_text(json.dumps(settings), encoding="utf8")
        denial = subprocess.run(["nanoda_bin", str(config)], env=env,
                                text=True, capture_output=True)
        msg = 'unpermitted axiom "Classical.choice"'
        if denial.returncode == 0 or msg not in denial.stderr+denial.stdout:
            raise ValueError("Negative control failed")
        print("Negative control exit",denial.returncode, msg)
        print("PASS complete project export and external replay")

if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve())
