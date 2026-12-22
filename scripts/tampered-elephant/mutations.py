"""Check the eleven contracts and reject a changed conclusion at each application."""
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile

CLIENT = Path(__file__).with_name("Consumer.lean")
ROOT = "TamperedElephant"
CHANGES = {
    "repaired": ("0 ∉ nested n", "0 ∈ nested n"),
    "sparse_branch": ("Sparse (branch b)", "¬Sparse (branch b)"),
    "drift": ("^ 3 - 1", "^ 3 - 0"),
    "escape": ("nhds 0", "nhds 1"),
    "raw": ("< R *", "> R *"),
    "separation": ("1 - 512", "1 + 512"),
    "centers": ("1 / 2 ≤", "3 / 2 ≤"),
    "proper": ("front n ⊂ range n", "front n = range n"),
    "unbiased": ("= 0", "= 1"),
    "critical": ("≤ 3 *", "≤ 0 *"),
    "collapse": ("nhds 0", "nhds 1"),
}


def require(ok, message):
    if not ok:
        sys.exit(message)


def sources():
    files = [Path(ROOT + ".lean"), *Path(ROOT).glob("*.lean"), CLIENT,
             CLIENT.with_name("Witness.lean")]
    graph = {}
    for path in files:
        text = path.read_text()
        require("/-!" in text, f"Missing module description in {path}")
        for i, line in enumerate(text.splitlines(), 1):
            require(len(line) <= 100 and line == line.rstrip(), f"Line format {path}:{i}")
        require(not re.search(r"\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|"
                              r"opaque|partial|set_option)\b", text), f"Proof escape in {path}")
        imports = re.findall(r"^(?:public )?import (\S+)", text, re.M)
        require(all(m == ROOT or m.startswith((ROOT + ".", "Mathlib.")) for m in imports),
                f"Unexpected import in {path}")
        if path.parent != CLIENT.parent:
            graph[".".join(path.with_suffix("").parts)] = [m for m in imports if m.startswith(ROOT)]
    seen, pending = set(), [ROOT]
    while pending:
        name = pending.pop()
        if name not in seen:
            seen.add(name)
            pending.extend(graph[name])
    require(seen == graph.keys(), f"Unreachable modules {graph.keys() - seen}")
    print(f"Checked {len(seen)} reachable {ROOT} modules")


def axioms():
    report = sys.stdin.read()
    print(report, end="")
    names = {ROOT + "." + name for name in CHANGES}
    seen = set()
    for name, raw in re.findall(r"'([^'\n]+)' depends on axioms:\s*\[([^\]]*)\]", report):
        deps = {s.strip() for s in raw.split(",")}
        require(deps <= {"propext", "Classical.choice", "Quot.sound"},
                f"Unexpected dependencies of {name}: {deps}")
        seen.add(name)
    require(seen == names, f"Unexpected or missing reports {names ^ seen}")


def controls():
    header, *blocks = CLIENT.read_text().split("#print axioms")[0].split("#check (")
    expected = {}
    client = header
    for block in blocks:
        name = block.split()[0].lstrip("@")
        old, new = CHANGES[name]
        require(block.count(old) == 1, f"Ambiguous mutation of {name}")
        expected[client.count("\n") + 1] = name
        client += "#check (" + block.replace(old, new)
    require(list(expected.values()) == list(CHANGES), "Incomplete consumer")
    with tempfile.TemporaryDirectory() as folder:
        path = Path(folder) / "Controls.lean"
        path.write_text(client)
        result = subprocess.run(["lake", "env", "lean", "--json", str(path)], timeout=180,
                                capture_output=True, text=True)
        errors = [m for line in result.stdout.splitlines() if line.startswith("{")
                  if (m := json.loads(line))["severity"] == "error"]
        require(result.returncode == 1 and len(errors) == len(expected)
                and {m["pos"]["line"] for m in errors} == expected.keys()
                and all("type mismatch" in m["data"].lower() and
                        expected[m["pos"]["line"]] in m["data"] for m in errors),
                result.stdout + result.stderr)
        for name in expected.values():
            print(f"REJECTED {ROOT}.{name}")


if __name__ == "__main__":
    mode = sys.argv[1] if len(sys.argv) > 1 else "controls"
    {"sources": sources, "axioms": axioms, "controls": controls}[mode]()
