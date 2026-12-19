#!/usr/bin/env python3
"""Independent crosscheck of the SHA-256 digests listed in the Reproducibility section of
paper.md against the files in code/.

Uses Python hashlib only. Reads every Markdown list item of the form
    - `<file>` ...: `<64 hex digest>`
(or legacy LaTeX \\item \\texttt{<file>} ... \\texttt{<64 hex digest>})
from paper.md, recomputes the SHA-256 of code/<file> over its raw bytes and compares.
Prints one deterministic line per file and exits 0 only on ALL MATCH.
Run from anywhere: python3 code/crosscheck_sha.py

Signed-by: mik-tf <mik-tf@noreply.invalid>
"""
import hashlib
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
PAPER = os.path.dirname(HERE)

MD_ITEM = re.compile(r"^\s*-\s*`(?P<name>[^`]+)`[^\n]*?:\s*`(?P<sha>[0-9a-f]{64})`\s*$", re.M)
TEX_ITEM = re.compile(r"\\item \\texttt\{(?P<name>[^}]+)\}[^\n]*?\\\\\s*\\texttt\{(?P<sha>[0-9a-f]{64})\}")


def main():
    text = open(os.path.join(PAPER, "paper.md"), encoding="utf-8").read()
    rows = [(m.group("name"), m.group("sha")) for m in MD_ITEM.finditer(text)]
    if not rows:
        rows = [(m.group("name").replace("\\_", "_"), m.group("sha")) for m in TEX_ITEM.finditer(text)]
    bad = 0
    for name, want in rows:
        rel = name[5:] if name.startswith("code/") else name
        path = os.path.join(HERE, rel)
        if not os.path.isfile(path):
            print(f"MISSING {name}")
            bad += 1
            continue
        got = hashlib.sha256(open(path, "rb").read()).hexdigest()
        ok = got == want
        bad += not ok
        print(f"{'match' if ok else 'DIFFER'} {name} {got}")
    print(f"files listed: {len(rows)}")
    if rows and not bad:
        print("ALL MATCH")
        return 0
    print("MISMATCH")
    return 1


if __name__ == "__main__":
    sys.exit(main())
