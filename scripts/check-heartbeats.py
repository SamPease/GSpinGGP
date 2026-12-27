#!/usr/bin/env python3
"""Keep the overrides of Lean's heartbeat limits few and visible.

Large overrides are the proofs most likely to break when Lean or Mathlib is updated. This counts the
overrides `set_option maxHeartbeats N in` and `set_option synthInstance.maxHeartbeats N in` of the
project and fails if
  * one is above its limit in LIMITS (twice Lean's default), or is 0 (no limit at all), and
    scripts/heartbeat-allowlist.txt does not list it;
  * the allow-list has a line without its override, or two lines for the same thing;
  * one has no `in`: it would hold for the rest of its section or file, whatever its value;
  * `maxHeartbeats` occurs anywhere else in a Lean file, comments and strings included, or in
    lakefile.toml. So an override that this script fails to recognize is reported, not missed.

Allow-list format, `#` starts a comment line:
    file | declaration | option | value | reason
The declaration is the name as written in the source. If K overrides agree in the first four fields
(one on the declaration and one inside its proof, or two declarations with the same short name), they
share a line with the value written `N x K`. An override on something without a name (an `example`, an
unnamed instance, a command) cannot be listed: name it, or stay within the limit.

Usage: scripts/check-heartbeats.py    (from anywhere; no build needed)
"""
import re
import sys
from collections import defaultdict
from pathlib import Path

LIMITS = {"maxHeartbeats": 400000, "synthInstance.maxHeartbeats": 40000}
ROOT = Path(__file__).resolve().parent.parent
ALLOWLIST = "scripts/heartbeat-allowlist.txt"

OVERRIDE = re.compile(r"\bset_option\s+((?:[\w.]+\.)?maxHeartbeats)\s+(\w+)(\s+in\b)?")
MODIFIER = re.compile(
    r"(?:private|protected|public|noncomputable|unsafe|partial|nonrec|meta|local|scoped)\b")
COMMAND_IN = re.compile(r"(?:set_option|open|omit|include|variable|attribute|universe)\b")
KEYWORD = r"(?:theorem|lemma|def|abbrev|instance|structure|class|inductive|axiom|opaque|example)\b"
DECL = re.compile(
    r"(?:theorem|lemma|def|abbrev|instance|structure|class(?:\s+inductive)?|inductive|axiom|opaque)\b"
    r"(?:\s*\(priority\s*:=[^)]*\))?\s+((?:«[^»]*»|[^\s:(){}\[\]⦃⦄.«])+(?:\.(?:«[^»]*»|[^\s:(){}\[\]⦃⦄.«])+)*)")
WORD = re.compile(r"[\w.!?'«»]+")
CHAR = re.compile(r"'(?:[^'\\\n]|\\(?:x[0-9a-fA-F]{2}|u[0-9a-fA-F]{4}|.))'")
RAW = re.compile(r'r(#*)"')
# Lines at the left margin that continue the command above them.
CONTINUATION = re.compile(r"(?:by|where|termination_by|decreasing_by|fun|from)\b|[|:)}\]⟩·<]")


def blank(src: str) -> str:
    """Replace comments, strings and character literals by spaces, keeping newlines and positions."""
    out, i, n = [], 0, len(src)
    while i < n:
        end = i
        start_of_token = i == 0 or not re.match(r"[\w.'!?]", src[i - 1])
        if src.startswith("/-", i):
            depth, end = 1, i + 2
            while depth and end < n:
                if src.startswith("/-", end):
                    depth, end = depth + 1, end + 2
                elif src.startswith("-/", end):
                    depth, end = depth - 1, end + 2
                else:
                    end += 1
        elif src.startswith("--", i):
            end = src.find("\n", i)
            end = n if end < 0 else end
        elif start_of_token and (m := CHAR.match(src, i)):
            end = m.end()
        elif start_of_token and (m := RAW.match(src, i)):
            end = src.find('"' + m.group(1), m.end())
            end = n if end < 0 else end + 1 + len(m.group(1))
        elif src[i] == '"':
            end = i + 1
            while end < n and src[end] != '"':
                end += 2 if src[end] == "\\" else 1
            end = min(end + 1, n)
        if end > i:
            out.append(re.sub(r"[^\n]", " ", src[i:end]))
            i = end
        else:
            out.append(src[i])
            i += 1
    return "".join(out)


def bracket_end(code: str, i: int) -> int:
    """The position after the bracket that closes the one at `i`, or -1."""
    depth = 0
    while i < len(code):
        depth += (code[i] in "([{⦃⟨") - (code[i] in ")]}⦄⟩")
        i += 1
        if depth == 0:
            return i
    return -1


def declared_name(code: str, i: int) -> str | None:
    """The name declared by the command at `i`, after attributes, modifiers and `… in` commands."""
    while True:
        while i < len(code) and code[i].isspace():
            i += 1
        if code.startswith("@[", i):
            i = bracket_end(code, i + 1)
            if i < 0:
                return None
        elif m := MODIFIER.match(code, i):
            i = m.end()
        elif m := COMMAND_IN.match(code, i):
            # Its `in`: the first one outside brackets, before any other command.
            i = m.end()
            while True:
                if i >= len(code):
                    return None
                if code[i] in "([{⦃⟨":
                    i = bracket_end(code, i)
                    if i < 0:
                        return None
                elif w := WORD.match(code, i):
                    i = w.end()
                    if w.group() == "in":
                        break
                    if re.fullmatch(KEYWORD, w.group()) or COMMAND_IN.fullmatch(w.group()):
                        return None
                else:
                    i += 1
        else:
            m = DECL.match(code, i)
            return m.group(1) if m else None


def declaration(code: str, m: re.Match) -> str | None:
    """The declaration an override `… in` belongs to; `None` when in doubt."""
    if name := declared_name(code, m.end()):
        return name
    if m.start() == 0 or code[m.start() - 1] == "\n":
        return None  # a command, but not on a declaration with a name
    # Inside a proof or a term: the command it is part of starts at the left margin above.
    line = code.rfind("\n", 0, m.start()) + 1
    while True:
        if not code[line].isspace() and not CONTINUATION.match(code, line):
            return declared_name(code, line)
        if line == 0:
            return None
        line = code.rfind("\n", 0, line - 1) + 1


def read_allowlist(errors: list[str]) -> dict[tuple, tuple[int, int]]:
    """(file, declaration, option, value) ↦ (number of overrides, line)."""
    allowed = {}
    for i, text in enumerate((ROOT / ALLOWLIST).read_text(encoding="utf-8").splitlines(), 1):
        if not text.strip() or text.startswith("#"):
            continue
        fields = [f.strip() for f in text.split("|", 4)]
        value = re.fullmatch(r"([0-9]+)(?: x ([0-9]+))?", fields[3]) if len(fields) == 5 else None
        if not value or not all(fields):
            errors.append(f"{ALLOWLIST}:{i}: expected `file | declaration | option | value | reason`")
            continue
        key = (*fields[:3], int(value.group(1)))
        if key in allowed:
            errors.append(f"{ALLOWLIST}:{i}: same as line {allowed[key][1]}; for several overrides "
                          "write the value as `N x K`")
            continue
        allowed[key] = (int(value.group(2) or 1), i)
    return allowed


def main() -> int:
    errors, count, large = [], 0, defaultdict(list)
    for path in [ROOT / "GSpinGGP.lean", *sorted((ROOT / "GSpinGGP").rglob("*.lean"))]:
        rel = path.relative_to(ROOT).as_posix()
        src = path.read_text(encoding="utf-8")
        if "maxHeartbeats" not in src:
            continue
        code = blank(src)
        matched = set()
        for m in OVERRIDE.finditer(code):
            where = f"{rel}:{code.count(chr(10), 0, m.start()) + 1}"
            option = m.group(1)
            matched.add(m.end(1) - len("maxHeartbeats"))
            count += 1
            try:
                value = int(m.group(2), 0)
            except ValueError:
                errors.append(f"{where}: cannot read the value of {option}: {m.group(2)}")
                continue
            if option not in LIMITS:
                errors.append(f"{where}: unknown option {option}")
            elif not m.group(3):
                errors.append(f"{where}: `{option} {value}` without `in` holds for the rest of its "
                              "section or file; put it on the declarations that need it")
            elif value == 0 or value > LIMITS[option]:
                what = "removes the limit" if value == 0 else f"is above {LIMITS[option]}"
                name = declaration(code, m)
                if name is None:
                    errors.append(f"{where}: `{option} {value}` {what}, and is not on a declaration "
                                  "whose name can be determined")
                else:
                    large[(rel, name, option, value)].append((where, what))
        for m in re.finditer("maxHeartbeats", src):
            if m.start() not in matched:
                line = src.count("\n", 0, m.start()) + 1
                errors.append(f"{rel}:{line}: `maxHeartbeats` not in a `set_option` that this script "
                              "recognizes (reword it if it is only text)")
    if "maxHeartbeats" in (ROOT / "lakefile.toml").read_text(encoding="utf-8"):
        errors.append("lakefile.toml: sets `maxHeartbeats` for the whole project")

    allowed = read_allowlist(errors)
    for key, places in large.items():
        rel, name, option, value = key
        listed = allowed.get(key, (0, 0))[0]
        if listed == 0:
            for where, what in places:
                errors.append(f"{where}: `{option} {value}` on {name} {what} and is not in {ALLOWLIST}")
        elif listed != len(places):
            errors.append(f"{', '.join(w for w, _ in places)}: {len(places)} overrides "
                          f"`{option} {value}` on {name}, but {ALLOWLIST} allows {listed}")
    for key, (_, i) in allowed.items():
        if key not in large:
            errors.append(f"{ALLOWLIST}:{i}: no such override (remove or update the line): {key[1]}")

    for e in errors:
        print("ERROR: " + e)
    if not errors:
        print(f"Heartbeat check passed: {count} overrides, {sum(map(len, large.values()))} above the "
              f"limits, all in {ALLOWLIST}.")
    return 1 if errors else 0


if __name__ == "__main__":
    sys.exit(main())
