"""Validate the statement map against the frozen TeX sources."""

import argparse
import csv
import re
import subprocess
import tempfile
from pathlib import Path


FORMALIZATION = Path(__file__).resolve().parent
ROOT = FORMALIZATION.parent
MAIN = ROOT / "reference/manuscript/stokes-pinch-off.tex"
INCLUDE = re.compile(r"\\input\{([^{}]+)\}")
STATEMENT = re.compile(
    r"\\begin\{(theorem|lemma|proposition|corollary)\}(.*?)\\end\{\1\}", re.DOTALL
)
LABEL = re.compile(r"\\label\{([^{}]+)\}")
HEADER = re.compile(r"^\s*(?:\[[^\]]*\]\s*)?((?:\\label\{[^{}]+\}\s*)+)")


def manuscript_statements(path):
    text = "\n".join(line.split("%", 1)[0] for line in path.read_text().splitlines())
    for match in STATEMENT.finditer(text):
        kind, body = match.groups()
        header = HEADER.match(body)
        if header is None:
            raise SystemExit(f"Formal statement without a label in {path}")
        labels = tuple(LABEL.findall(header[1]))
        yield labels, (kind, path.relative_to(ROOT).as_posix(), text.count("\n", 0, match.start()) + 1)
    for name in INCLUDE.findall(text):
        yield from manuscript_statements(path.with_name(name + ".tex"))


def check_map():
    with (FORMALIZATION / "claim-map.tsv").open(newline="") as source:
        rows = list(csv.DictReader(source, delimiter="\t"))
    actual = dict(manuscript_statements(MAIN))
    supplied = {}
    for row in rows:
        labels = (row["tex_label"], *filter(None, row["tex_label_aliases"].split(",")))
        if labels in supplied:
            raise SystemExit(f"Duplicate statement {labels[0]}")
        supplied[labels] = (row["kind"], row["tex_source"], int(row["tex_line"]))
        module_path = "formalization/" + row["lean_module"].replace(".", "/") + ".lean"
        if module_path != row["lean_file"]:
            raise SystemExit(f"Module path mismatch at {labels[0]}")
    if supplied != actual:
        missing = actual.items() - supplied.items()
        stale = supplied.items() - actual.items()
        raise SystemExit(f"Claim map differs from TeX. Missing: {sorted(missing)}. Stale: {sorted(stale)}")
    if len({row["lean_module"] for row in rows}) != len(rows):
        raise SystemExit("Each manuscript statement must have its own Lean module")
    if len({row["printed_number"] for row in rows}) != len(rows):
        raise SystemExit("Each manuscript statement must have its own printed number")
    return rows


def check_complete(rows):
    missing = [row["printed_number"] for row in rows if not (ROOT / row["lean_file"]).is_file()]
    if missing:
        raise SystemExit("Missing target modules for " + ", ".join(missing))
    sources = sorted((FORMALIZATION / "DropFormation").rglob("*.lean"))
    modules = ["DropFormation", *(
        ".".join(path.relative_to(FORMALIZATION).with_suffix("").parts) for path in sources
    )]
    subprocess.run(["lake", "--wfail", "build"], cwd=FORMALIZATION, check=True)
    imports = "\n".join("import " + module for module in modules)
    checks = "\n".join(f'#check_dropformation_axioms {row["lean_module"]}.result' for row in rows)
    with tempfile.TemporaryDirectory(prefix="dropformation-coverage-") as scratch:
        source = Path(scratch) / "Coverage.lean"
        source.write_text(
            f"import VerifyAxioms\n{imports}\n\n{checks}\n"
            f"#check_dropformation_modules DropFormation count {len(modules)}\n"
        )
        subprocess.run(
            ["lake", "env", "lean", "-DwarningAsError=true", "-DautoImplicit=false",
             "-DrelaxedAutoImplicit=false", str(source)], cwd=FORMALIZATION, check=True
        )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--complete", action="store_true",
                        help="Build and audit every Lean module and mapped result")
    args = parser.parse_args()
    rows = check_map()
    print(f"Mapped {len(rows)} numbered statements to unique Lean module paths")
    if args.complete:
        check_complete(rows)


if __name__ == "__main__":
    main()
