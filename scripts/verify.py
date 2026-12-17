"""Assemble the Lean modules in dependency order and optionally check them under lake env."""
import argparse
import csv
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parents[1]
META = ROOT / "scripts/grouped"
BUILD = ROOT / ".lake/grouped"
AUDITS = ("TheoremFAudit", "MilnorTests", "HomologyAudit", "Audit", "TheoremGAudit")
PAPER = ("LowerCentralLength", "LinkApplications", "MainResults")
IMPORT = re.compile(r"^(?:module|(?:public |meta )*import (.+))$", re.M)


def read(path):
    return path.read_text(encoding="utf-8")


def require(ok, message):
    if not ok:
        raise ValueError(message)


def reconstruct(update_map=False):
    headers = json.loads(read(META / "headers.json"))
    records = {name: [] for name in headers}
    for row in csv.DictReader(read(META / "source-map.tsv").splitlines(), delimiter="\t"):
        records[row["block"]].append(row)

    checked, available, inputs = set(), set(), {}
    for block, header in headers.items():
        for line in header:
            if not line.strip() or line == "module":
                continue
            dep = IMPORT.fullmatch(line)[1]
            if dep in headers:
                require(dep + ".lean" in inputs, f"out-of-order import {dep}")
            else:
                available.add(dep)
        parts = ["\n".join(header) + "\n"]
        line = len(header) + 1
        for row in records[block]:
            name = row["module"]
            require(name not in checked, f"duplicate module {name}")
            if update_map:
                row["line"] = str(line)
            require(line == int(row["line"]), f"line moved at {name}, run with --update-map")
            source = read(ROOT / "Parafree" / (name + ".lean"))
            for dep in IMPORT.findall(source):
                if not dep:
                    continue
                require(dep in available, f"{name} imports unavailable {dep}")
            if int(row["outer_section"]):
                source = "section\n" + source + "\nend\n"
            if block in ("CoreProofs", "FurtherProofs"):
                body = IMPORT.sub("", source) + "\n"
            else:
                body = "\n".join("" if IMPORT.fullmatch(s) else s for s in source.splitlines()) + "\n"
            body += "end\n" * int(row["end_count"])
            parts.append(body)
            line += body.count("\n")
            checked.add(name)
            available.add("Parafree." + name)
        inputs[block + ".lean"] = "".join(parts)

    manifest = re.findall(r"^public import Parafree\.(\w+)$", read(ROOT / "Parafree.lean"), re.M)
    require(set(manifest) == checked | set(PAPER) and len(manifest) == len(set(manifest)),
            "check imports in Parafree.lean")
    require(set(manifest) == {p.stem for p in (ROOT / "Parafree").glob("*.lean")},
            "library inventory differs from the public imports")
    for module in PAPER:
        for dep in IMPORT.findall(read(ROOT / "Parafree" / (module + ".lean"))):
            if dep.startswith("Parafree."):
                require(dep in available, f"{module} imports unavailable {dep}")
        available.add("Parafree." + module)
    if update_map:
        with (META / "source-map.tsv").open("w", encoding="utf-8", newline="") as out:
            fields = ["block", "line", "end_count", "outer_section", "module"]
            writer = csv.DictWriter(out, fields, delimiter="\t", lineterminator="\n")
            writer.writeheader()
            for rows in records.values():
                writer.writerows(rows)
    code = "import Converse\n"
    for audit in AUDITS:
        name = audit + ".lean"
        body = re.sub("^import .+$", "", read(ROOT / "scripts/audits" / name), flags=re.M)
        code += f"\n-- {name}\n{body}\n"
    inputs["FullChecks.lean"] = code
    for name in ("Scope.lean", "GroupReplay.lean"):
        inputs[name] = read(META / name)
    print(f"Source map OK: {len(checked)} modules, {len(headers)} blocks, "
          f"{code.count('#print axioms')} axiom reports and {len(PAPER)} paper modules.", flush=True)
    return inputs, list(headers)


def grouped(inputs, blocks, run, resume):
    BUILD.mkdir(parents=True, exist_ok=True)
    for name, source in inputs.items():
        (BUILD / name).write_bytes(source.encode("utf-8"))
    if not run:
        return
    env = os.environ.copy()
    env["LEAN_PATH"] = os.pathsep.join([str(BUILD), env.get("LEAN_PATH", "")])

    def lean(*args):
        print("lean", *args, flush=True)
        subprocess.run(["lean", *args], cwd=ROOT, env=env, check=True)

    def compile_module(path):
        lean("-j4", "-s65536", "-R", str(BUILD), "-o", str(path.with_suffix(".olean")), str(path))

    lean("--version")
    stamp = hashlib.sha256()
    for name in ("lean-toolchain", "lake-manifest.json", "lakefile.toml"):
        stamp.update(read(ROOT / name).encode("utf-8"))
    for block in blocks:
        path = BUILD / (block + ".lean")
        stamp.update(path.read_bytes())
        key = path.with_suffix(".sha256")
        if resume and key.is_file() and read(key) == stamp.hexdigest() and path.with_suffix(".olean").is_file():
            print("Reusing", block, flush=True)
            continue
        key.unlink(missing_ok=True)
        compile_module(path)
        key.write_text(stamp.hexdigest(), encoding="ascii")

    # Keep the paper modules separate and use the grouped library as their base.
    (BUILD / "Parafree").mkdir(exist_ok=True)
    def grouped_import(match):
        return match[0] if match[1] in PAPER else ""

    for module in PAPER:
        path = Path("Parafree") / (module + ".lean")
        source = read(ROOT / path)
        source = re.sub(r"^public import Parafree\.(\w+)$", grouped_import, source, flags=re.M)
        source = source.replace("module\n", "module\npublic import Converse\n", 1)
        (BUILD / path).write_bytes(source.encode("utf-8"))
        compile_module(BUILD / path)
    audit = read(ROOT / "Audit.lean").replace("import Parafree\n", "import Parafree.MainResults\n")
    (BUILD / "PaperAudit.lean").write_bytes(audit.encode("utf-8"))
    lean("-j2", "-s65536", str(BUILD / "PaperAudit.lean"))
    for name in ("FullChecks", "Scope"):
        lean("-j2", "-s65536", str(BUILD / (name + ".lean")))
    lean("-j2", "-s65536", "--run", str(BUILD / "GroupReplay.lean"))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="write the inputs to .lake/grouped")
    parser.add_argument("--update-map", action="store_true", help="refresh module start lines after edits")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--lean", action="store_true", help="compile all blocks, check the paper and replay")
    mode.add_argument("--resume", action="store_true", help="reuse successfully compiled unchanged blocks")
    args = parser.parse_args()
    inputs, blocks = reconstruct(args.update_map)
    if args.write or args.lean or args.resume:
        grouped(inputs, blocks, args.lean or args.resume, args.resume)
