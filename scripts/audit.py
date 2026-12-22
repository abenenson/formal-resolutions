"""Check dependency metadata, source coverage, proof dependencies and consumer sensitivity."""
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

PIN = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"


def require(ok, message):
    if not ok:
        sys.exit(message)


def sources(root, client):
    require(Path("lean-toolchain").read_text().strip() == "leanprover/lean4:v4.36.0",
            "Unexpected Lean toolchain")
    packages = json.loads(Path("lake-manifest.json").read_text())["packages"]
    direct = [p for p in packages if not p["inherited"]]
    require(len(direct) == 1 and direct[0]["name"] == "mathlib"
            and direct[0]["rev"] == direct[0]["inputRev"] == PIN
            and f'rev = "{PIN}"' in Path("lakefile.toml").read_text(), "Unexpected dependency")
    require(f"public import {root}" in Path("FormalResolutions.lean").read_text().splitlines(),
            f"{root} missing from umbrella")
    graph = {}
    for path in [Path(root + ".lean"), *Path(root).rglob("*.lean"), client, client.with_name("Witness.lean")]:
        text = path.read_text()
        require("/-!" in text, f"Missing module description in {path}")
        for n, line in enumerate(text.splitlines(), 1):
            require(len(line) <= 100 and line == line.rstrip(), f"Line format in {path} at {n}")
        # Only the finite certificate needs a larger budget for kernel reductions.
        if path == Path("SeriesPositivity/Certificate.lean"):
            text = re.sub(r"^set_option maxHeartbeats 2000000$", "", text, count=1, flags=re.M)
        require(not re.search(r"\b(sorry|sorryAx|admit|axiom|native_decide|unsafe|implemented_by|"
                              r"extern|ofReduceBool|ofReduceNat|opaque|partial|set_option)\b", text),
                f"Unexpected proof feature in {path}")
        imports = re.findall(r"^(?:public )?import (\S+)", text, re.M)
        require(all(m == root or m.startswith((root + ".", "Mathlib.")) for m in imports),
                f"Unexpected import in {path}")
        if path.parent != client.parent:
            graph[".".join(path.with_suffix("").parts)] = [m for m in imports if m.startswith(root)]
    seen, pending = set(), [root]
    while pending:
        name = pending.pop()
        if name not in seen:
            seen.add(name)
            pending.extend(graph[name])
    require(seen == graph.keys(), f"Unreachable modules {graph.keys() - seen}")
    print(f"Checked toolchain, Mathlib pin and {len(seen)} reachable modules")


def axioms(client, required):
    report = sys.stdin.read()
    print(report, end="")
    names = set(re.findall(r"^#print axioms (\S+)", client.read_text(), re.M))
    require(required <= names, "Incomplete declaration list")
    seen = set()
    for name, raw in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", report):
        deps = {s.strip() for s in raw.split(",")}
        require(deps <= {"propext", "Classical.choice", "Quot.sound"},
                f"Unexpected dependencies of {name}: {deps}")
        seen.add(name)
    require(names == seen, f"Unexpected or missing reports {names ^ seen}")


def controls(root, client, contracts):
    # Each contract has its own #check. Match the error to its term and line.
    source = client.read_text().split("#print axioms")[0]
    expected = {}
    for name, (before, after, _) in contracts.items():
        term = name.rsplit(".", 1)[-1]
        marker = "#check (" + term + " "
        require(source.count(marker) == 1, f"Missing or repeated check of {name}")
        start = source.index(marker)
        block = source[start:].split("#check", 2)[1]
        require(block.count(before) == 1 and "\n" not in before + after,
                f"Ambiguous mutation for {name}")
        expected[source[:start].count("\n") + 1] = name
        pos = source.index(before, start)
        source = source[:pos] + after + source[pos + len(before):]
    require(len(expected) == source.count("#check"), "Uncovered controls")
    with tempfile.TemporaryDirectory() as folder:
        path = Path(folder) / "Controls.lean"
        path.write_text(source)
        result = subprocess.run(["lake", "env", "lean", "--json", str(path)], timeout=180,
                                capture_output=True, text=True)
        messages = [json.loads(s) for s in result.stdout.splitlines() if s.startswith("{")]
        errors = [m for m in messages if m["severity"] == "error"]
        require(result.returncode == 1 and len(errors) == len(expected)
                and {m["pos"]["line"] for m in errors} == expected.keys()
                and all("type mismatch" in m["data"].lower() for m in errors),
                result.stdout + result.stderr)
        for line in sorted(expected):
            print("REJECTED", expected[line], flush=True)
        if linter := os.environ.get("STATEMENT_LINT"):
            flags = [arg for name, (_, _, k) in contracts.items() if k is not None
                     for arg in ("--decl", f"{name}:{k}")]
            subprocess.run([sys.executable, "-B", linter, "run", "--project", str(Path.cwd()),
                            "--module", root, "--strict", "--out", str(Path(folder) / "lint"),
                            *flags], check=True)


def main(script, root, contracts):
    client = Path(script).with_name("Consumer.lean")
    mode = sys.argv[1] if len(sys.argv) > 1 else "controls"
    if mode == "sources":
        sources(root, client)
    elif mode == "axioms":
        axioms(client, contracts.keys())
    elif mode == "controls":
        controls(root, client, contracts)
    else:
        sys.exit("expected sources, axioms or controls")
