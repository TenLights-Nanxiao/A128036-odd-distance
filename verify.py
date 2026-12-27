"""Compile and replay the published Lean modules with no network or third-party Python packages."""
from pathlib import Path
import argparse, hashlib, os, re, shutil, subprocess, sys, tempfile

ROOT = Path(__file__).resolve().parent
MODULES = ["A128036", "Generate", "Audit", "PriorBridge", "Perfect", "Historical", "Comparison", "Extension"]
def run():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", default="lean", help="Lean 4.26.0 executable (or set PATH)")
    args = parser.parse_args()
    lean = shutil.which(args.lean)
    if not lean:
        raise SystemExit("Lean 4.26.0 not found. Pass its executable with --lean.")
    ln = str(Path(lean).absolute())
    with tempfile.TemporaryDirectory(prefix="A128036-") as tmp:
        build = Path(tmp)
        env = dict(os.environ, LEAN_PATH=str(build))
        def invoke(*argv):
            p = subprocess.run([ln, *argv], env=env, cwd=build, text=True,
                               encoding="utf-8", errors="replace", stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            print(p.stdout, end="", flush=True)
            if p.returncode:
                raise SystemExit(p.returncode)
            return p.stdout
        for name in ["lean-toolchain"] + [m+".lean" for m in MODULES+["Replay"]]:
            shutil.copyfile(ROOT/name, build/name)
            print("SHA256", hashlib.sha256((build/name).read_bytes()).hexdigest(), name)
        if not re.search(r"\bversion 4\.26\.0\b",invoke("--version")):
            raise SystemExit("Use Lean 4.26.0 for this replay.")
        opts = ["-t0", "-DwarningAsError=true"]
        for m in MODULES:
            print("Check", m, flush=True)
            out = invoke(*opts, "-o", m+".olean", m+".lean")
            if "sorryAx" in out or "native_decide" in out:
                raise SystemExit("Unexpected proof dependency in "+m)
            for chunk in re.findall(r"depends on axioms: \[([^\]]*)\]", out):
                unknown = set(chunk.split(", ")) - {"propext", "Classical.choice", "Quot.sound"}
                if unknown:
                    raise SystemExit("Unexpected axioms: "+str(unknown))
            if m not in {"Generate"} and "depend" not in out:
                raise SystemExit("Missing axiom report in "+m)
        replay = invoke(*opts, "--run", "Replay.lean")
        if "PASS" not in replay.splitlines():
            raise SystemExit("No success marker in replay.")
if __name__ == "__main__":
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(encoding="utf-8")
    run()

