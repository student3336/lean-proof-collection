"""Clean rebuild and audit with the compiler selected by lean-toolchain."""
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

root = Path(__file__).resolve().parent
modules = ("Game", "Automaton", "Evaluation", "Result", "AutomatonSeven", "EvaluationSeven", "ResultSeven")
common = {"localGame", "localTwo", "computed", "descend", "exactPositions"}
targets = {"Result": ("OddFive", common | {"conjectureFourFive"}),
           "ResultSeven": ("OddSeven", common)}
allowed = {"propext", "Classical.choice", "Quot.sound"}
pattern = re.compile(r"\b(sorry|admit|axiom|unsafe|implemented_by|extern|native_decide)\b")
with tempfile.TemporaryDirectory() as tmp:
    work = Path(tmp)
    shutil.copy2(root / "lean-toolchain", work)
    env = dict(os.environ, LEAN_PATH=str(work))
    version = subprocess.check_output(["lean", "--version"], cwd=work, text=True).strip()
    if "version 4.16.0," not in version or "commit 128a1e6b0a82" not in version:
        raise RuntimeError(version)
    print(version)
    for name in modules:
        src = root / (name + ".lean")
        if pattern.search(src.read_text()):
            raise ValueError(f"Unapproved declaration or placeholder in {src.name}")
        shutil.copy2(src, work)
        cmd = ["lean", "-DwarningAsError=true", "-o", name + ".olean", src.name]
        result = subprocess.run(cmd, cwd=work, env=env, text=True, stdout=subprocess.PIPE,
                                stderr=subprocess.STDOUT)
        print("$", " ".join(cmd))
        print(result.stdout, end="")
        result.check_returncode()
        if name in targets:
            namespace, required = targets[name]
            rows = re.findall(rf"'{namespace}\.(\w+)' depends on axioms: \[([^\]]*)\]", result.stdout)
            if {key for key, _ in rows} != required:
                raise RuntimeError("Incomplete axiom audit")
            for key, deps in rows:
                if set(deps.split(", ")) - allowed:
                    raise RuntimeError(f"Unexpected dependency for {key}: {deps}")
    print("PASS: 7 clean modules, 11 audited declarations, no placeholders.")
