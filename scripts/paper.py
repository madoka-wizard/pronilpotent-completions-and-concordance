"""Check the article, the proof map and Lean entry points. Optionally rebuild the PDF."""
import argparse
from pathlib import Path
import re
import shutil
import subprocess

ROOT = Path(__file__).resolve().parents[1]
PAPER = ROOT / "paper/pronilpotent.tex"
MAP = ROOT / "docs/proof-map.md"
LABELS = {
    "th:global": "A", "co:orr": "A.1",
    "th:local": "B", "co:geometry": "B.1", "co:parafree": "B.2",
    "th:pro": "C", "co:proint": "C.1", "th:genus": "D",
    "th:residual": "E", "co:loc": "E.1",
    "th:links": "F", "co:surfaces": "F.1", "th:freequot": "G",
    "pr:oneprime": "7.1", "rem:ico": "7.2", "pr:song": "9.1", "pr:length": "9.2",
    "le:cyclicimage": "9.3",
}
LINK = re.compile(r"\[([A-G0-9.]+)\]\(\.\./paper/pronilpotent\.tex#L(\d+)\)")
TOKEN = re.compile(r"\\section\{|\\begin\{(mainthm|introcor|lemma|prop|remark)\}")


def read(path):
    return path.read_text(encoding="utf-8")


def check(ok, why):
    if not ok:
        raise SystemExit(why)


def index_paper(source):
    section = item = main = cor = 0
    numbers, lines = {}, {}
    for lineno, line in enumerate(source.splitlines(), start=1):
        text = line.partition("%")[0]
        token = TOKEN.search(text)
        if not token:
            continue
        kind = token[1]
        if kind is None:
            section += 1
            item = 0
            continue
        label = re.search(r"\\label\{([^}]+)\}", text)
        check(label, f"Expected a label on line {lineno}")
        if kind == "mainthm":
            main += 1
            cor = 0
            number = chr(64 + main)
        elif kind == "introcor":
            cor += 1
            number = f"{chr(64 + main)}.{cor}"
        else:
            item += 1
            number = f"{section}.{item}"
        check(label[1] not in numbers, f"Duplicate label {label[1]}")
        numbers[label[1]] = number
        lines[number] = lineno
    for label, number in LABELS.items():
        check(numbers.get(label) == number, f"Review {label}: expected {number}, got {numbers.get(label)}")
    return numbers, lines


def check_entries(source, lines, update):
    readme = read(ROOT / "README.md")
    main = read(ROOT / "Parafree/MainResults.lean")
    audit = read(ROOT / "Audit.lean")
    title = re.search(r"\\newcommand\{\\papertitle\}\{([^}]+)\}", source)[1]
    byline = re.search(r"\\newcommand\{\\paperauthors\}\{([^}]+)\}", source)[1]
    authors = byline.split(", ")
    check(title in readme and title in main, "Title differs from the paper")
    check(byline in main and (", ".join(authors[:-1]) + " and " + authors[-1]) in readme,
          "Author list differs from the paper")
    proof_map = read(MAP)
    check({n for n, _ in LINK.findall(proof_map)} == set(lines), "Incomplete paper links in proof map")
    revised = LINK.sub(lambda m: f"[{m[1]}](../paper/pronilpotent.tex#L{lines[m[1]]})", proof_map)
    if update:
        MAP.write_bytes(revised.encode("utf-8"))
    check(update or proof_map == revised, "Paper anchors moved. Run python scripts/paper.py --update-links")
    for number in lines:
        if number in ("F", "F.1", "G") or not number[0].isalpha():
            continue
        name = "corollary" + number.replace(".", "") if "." in number else "theorem" + number
        check(f"#check {name}\n" in audit, f"Audit missing {name}")
    entries = "\n".join(read(ROOT / "Parafree" / f"{m}.lean")
                         for m in ("MainResults", "LowerCentralLength", "LinkApplications"))
    names = set(re.findall(r"^(?:theorem|alias) (\w+)", entries, re.M))
    checks = set(re.findall(r"^#check (\w+)$", audit, re.M))
    check(checks == names, f"Audit and public statements differ: {checks ^ names}")
    for path in [ROOT / "README.md", ROOT / "THIRD-PARTY.md", *ROOT.glob("docs/*.md")]:
        for link in re.findall(r"\]\(([^)]+)\)", read(path)):
            if link.startswith(("https://", "http://", "#")):
                continue
            target, _, anchor = link.partition("#")
            file = path.parent / target
            check(file.exists(), f"{path.name}: missing {link}")
            if anchor.startswith("L"):
                check(0 < int(anchor[1:]) <= len(read(file).splitlines()), f"Invalid link: {link}")
    print(f"Paper OK: {len(authors)} authors, {len(lines)} numbered statements, {len(checks)} Lean checks.")


def build_pdf(numbers):
    build = ROOT / ".lake/paper"
    build.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(PAPER, build / PAPER.name)
    subprocess.run(["latexmk", "-norc", "-pdf", "-pdflatex=pdflatex -no-shell-escape %O %S",
                    "-halt-on-error", "-interaction=nonstopmode", PAPER.name], cwd=build, check=True)
    aux = read(build / "pronilpotent.aux")
    actual = dict(re.findall(r"\\newlabel\{([^}]+)\}\{\{([^}]+)\}", aux))
    for label, number in numbers.items():
        check(actual.get(label) == number, f"LaTeX numbering differs at {label}")
    log = read(build / "pronilpotent.log")
    check("undefined references" not in log and "undefined citations" not in log, "Unresolved references")
    shutil.copyfile(build / "pronilpotent.pdf", PAPER.with_suffix(".pdf"))
    print("Updated paper/pronilpotent.pdf")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", action="store_true", help="run latexmk and compare LaTeX labels")
    parser.add_argument("--update-links", action="store_true", help="refresh TeX line links in the proof map")
    args = parser.parse_args()
    source = read(PAPER)
    numbers, lines = index_paper(source)
    check_entries(source, lines, args.update_links)
    if args.build:
        build_pdf(numbers)
