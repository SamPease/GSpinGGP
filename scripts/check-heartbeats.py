#!/usr/bin/env python3
"""Keep the overrides of Lean's heartbeat limits few and visible.

Large overrides are the proofs most likely to break when Lean or Mathlib is updated. This prints the
number of `set_option maxHeartbeats` and `set_option synthInstance.maxHeartbeats` overrides in the
project, and fails if one is above LIMIT, or is 0 (no limit at all), without a line in
scripts/heartbeat-allowlist.txt. A line of that file with no matching override is an error too, so
the list shrinks with the overrides. Any other mention of `maxHeartbeats` in the code or in
lakefile.toml, which could raise the limit unseen, is an error.

Allow-list format, one override per line, `#` starts a comment line:
    file | declaration | option | value | reason
The declaration is the name as written in the source; an override without `in`, which holds for the
rest of its section or file, has the declaration `(section)`.

Usage: scripts/check-heartbeats.py    (from anywhere; no build needed)
"""
import re
import sys
from pathlib import Path

LIMIT = 400000
ROOT = Path(__file__).resolve().parent.parent
ALLOWLIST = "scripts/heartbeat-allowlist.txt"

OVERRIDE = re.compile(r"\bset_option\s+((?:[\w.]+\.)?maxHeartbeats)\s+(\w+)(\s+in\b)?")
MODIFIER = r"(?:private|protected|public|noncomputable|unsafe|partial|nonrec|meta|local|scoped)"
DECL = re.compile(
    r"(?<![\w.])(?:theorem|lemma|def|abbrev|instance|example|structure|class|inductive|axiom|opaque)"
    r"(?![\w.])[ \t\n]*([^\s:({\[⦃]*)")
# What may stand between `set_option … in` and the declaration it applies to.
PREFIX = re.compile(
    r"(?:\s+|@\[[^\]]*\]|" + MODIFIER + r"\b|(?:set_option|open|omit|include|variable)\b[^\n]*?\bin\b)*")


def blank_comments(src: str) -> str:
    """Replace comments and string literals by spaces, keeping newlines and positions."""
    out, i, depth, n = [], 0, 0, len(src)

    def skip(k: int) -> None:
        nonlocal i
        out.extend("\n" if c == "\n" else " " for c in src[i:i + k])
        i += k

    while i < n:
        two = src[i:i + 2]
        if two == "/-":
            depth += 1
            skip(2)
        elif depth and two == "-/":
            depth -= 1
            skip(2)
        elif depth:
            skip(1)
        elif two == "--":
            end = src.find("\n", i)
            skip((n if end < 0 else end) - i)
        elif src[i] == '"' and src[i - 1:i + 2] != "'\"'":
            j = i + 1
            while j < n and src[j] != '"':
                j += 2 if src[j] == "\\" else 1
            skip(min(j + 1, n) - i)
        else:
            out.append(src[i])
            i += 1
    return "".join(out)


def declaration(code: str, m: re.Match) -> str:
    if not m.group(3):
        return "(section)"
    d = DECL.match(code, PREFIX.match(code, m.end()).end())
    if not d:  # inside a proof or a term: the enclosing declaration
        before = list(DECL.finditer(code, 0, m.start()))
        d = before[-1] if before else None
    return (d.group(1) or "(anonymous)") if d else "(unknown)"


def main() -> int:
    errors, overrides = [], []
    files = [ROOT / "GSpinGGP.lean", *sorted((ROOT / "GSpinGGP").rglob("*.lean"))]
    for path in files:
        rel = path.relative_to(ROOT).as_posix()
        code = blank_comments(path.read_text(encoding="utf-8"))
        matched = set()
        for m in OVERRIDE.finditer(code):
            line = code.count("\n", 0, m.start()) + 1
            matched.add(m.start(1) + m.group(1).rindex("maxHeartbeats"))
            try:
                value = int(m.group(2), 0)
            except ValueError:
                errors.append(f"{rel}:{line}: cannot read the value of {m.group(1)}: {m.group(2)}")
                continue
            overrides.append((rel, line, declaration(code, m), m.group(1), value))
        for m in re.finditer("maxHeartbeats", code):
            if m.start() not in matched:
                line = code.count("\n", 0, m.start()) + 1
                errors.append(f"{rel}:{line}: `maxHeartbeats` outside a `set_option` command")
    if "maxHeartbeats" in (ROOT / "lakefile.toml").read_text(encoding="utf-8"):
        errors.append("lakefile.toml: sets `maxHeartbeats` for the whole project")

    allowed = {}
    for i, text in enumerate((ROOT / ALLOWLIST).read_text(encoding="utf-8").splitlines(), 1):
        if not text.strip() or text.startswith("#"):
            continue
        fields = [f.strip() for f in text.split("|", 4)]
        if len(fields) != 5 or not all(fields) or not fields[3].isdigit():
            errors.append(f"{ALLOWLIST}:{i}: expected `file | declaration | option | value | reason`")
            continue
        allowed[(fields[0], fields[1], fields[2], int(fields[3]))] = i

    large = [o for o in overrides if o[4] > LIMIT or o[4] == 0]
    used = set()
    for rel, line, decl, option, value in large:
        key = (rel, decl, option, value)
        if key in allowed:
            used.add(key)
        else:
            what = "removes the limit" if value == 0 else f"is above {LIMIT}"
            errors.append(f"{rel}:{line}: `{option} {value}` on {decl} {what} and is not in {ALLOWLIST}")
    for key, i in allowed.items():
        if key not in used:
            errors.append(f"{ALLOWLIST}:{i}: no such override (remove or update the line): {key[1]}")

    for e in errors:
        print("ERROR: " + e)
    if not errors:
        print(f"Heartbeat check passed: {len(overrides)} overrides, "
              f"{len(large)} above {LIMIT}, all in {ALLOWLIST}.")
    return 1 if errors else 0


if __name__ == "__main__":
    sys.exit(main())
