from __future__ import annotations

from pathlib import Path
import re


def _strip_comments_and_prose(lean_text: str) -> str:
    # Remove Lean block comments /- ... -/ and line comments -- ...
    no_block = re.sub(r"/-.*?-/", " ", lean_text, flags=re.DOTALL)
    cleaned_lines: list[str] = []
    for line in no_block.splitlines():
        code_part = line.split("--", 1)[0]
        # Skip markdown/prose notes if any
        if code_part.lstrip().startswith("#"):
            continue
        cleaned_lines.append(code_part)
    return "\n".join(cleaned_lines)


def audit_repo(root: Path) -> bool:
    lean_files = sorted(root.rglob("*.lean"))
    ok = True
    print(f"[Audit] Found {len(lean_files)} Lean files under {root}")
    for lf in lean_files:
        rel = lf.relative_to(root).as_posix()
        raw_text = lf.read_text(encoding="utf-8")
        code_only = _strip_comments_and_prose(raw_text)
        code_sorries = len(re.findall(r"\bsorry\b", code_only))
        raw_sorries = len(re.findall(r"\bsorry\b", raw_text))
        axiom_lines = [
            (idx + 1, line.strip())
            for idx, line in enumerate(code_only.splitlines())
            if re.match(r"^\s*axiom\b", line)
        ]
        print(
            f"  - {rel}: code_sorry={code_sorries} (raw_mentions={raw_sorries}), "
            f"axioms={len(axiom_lines)}"
        )
        if code_sorries > 0:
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
