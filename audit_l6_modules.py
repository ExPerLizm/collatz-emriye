from __future__ import annotations

from pathlib import Path
import re


def audit_repo(root: Path) -> bool:
    lean_files = sorted(root.rglob("*.lean"))
    ok = True
    print(f"[Audit] Found {len(lean_files)} Lean files under {root}")
    for lf in lean_files:
        rel = lf.relative_to(root).as_posix()
        text = lf.read_text(encoding="utf-8")
        sorry_hits = len(re.findall(r"\bsorry\b", text))
        axiom_lines = [
            (idx + 1, line.strip())
            for idx, line in enumerate(text.splitlines())
            if re.match(r"^\s*axiom\b", line)
        ]
        print(f"  - {rel}: sorry={sorry_hits}, axioms={len(axiom_lines)}")
        if sorry_hits > 0:
            ok = False
        for line_no, ax_line in axiom_lines:
            print(f"      [axiom L{line_no}] {ax_line}")

    required_docs = [
        "L6_OPEN_PROBLEM.md",
        "LEDGER.md",
        "SHA256SUMS.txt",
        "verify_l6_e_gates.py",
        "index.html",
    ]
    for doc in required_docs:
        exists = (root / doc).is_file()
        print(f"  - artifact {doc}: {'OK' if exists else 'MISSING'}")
        if not exists:
            ok = False
    return ok


if __name__ == "__main__":
    root_dir = Path(__file__).resolve().parent
    raise SystemExit(0 if audit_repo(root_dir) else 1)
