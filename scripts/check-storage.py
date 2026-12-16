"""Compare -Ycc-log output with Storage.scala at the recorded revision.

Use the standard library alone. The only normalization inside types is
ordering the names in finite capture sets and folding whitespace.
"""

import argparse
import difflib
from pathlib import Path
import re
import sys

REFERENCE = Path(__file__).resolve().parents[1] / "probes" / "Storage.expected"
CAPTURES = re.compile(r"\{([A-Za-z_]\w*(?:,\s*[A-Za-z_]\w*)*)\}")
INFO = re.compile(r"new info of value (\w+) = (.*)")


def normalize(ty):
    def order(match):
        names = (n.strip() for n in match.group(1).split(","))
        return "{" + ", ".join(sorted(names)) + "}"

    return CAPTURES.sub(order, " ".join(ty.split()))


def check(lines):
    specs = [line.split(" = ", 1) for line in REFERENCE.read_text().splitlines() if line]
    expected = {name: normalize(ty) for name, ty in specs}
    found = {}
    for line in lines:
        match = INFO.search(line)
        if match and match[1] in expected:
            name, ty = match[1], normalize(match[2])
            if name in found and found[name] != ty:
                sys.exit(f"Conflicting traces for {name}. Compile Storage.scala by itself.")
            found[name] = ty
    if not found:
        sys.exit("No Storage.scala types found. Include -Ycc-log -Ycc-verbose -color:never.")
    if found != expected:
        before = [f"{k} = {v}\n" for k, v in expected.items()]
        after = [f"{k} = {found.get(k, '<missing>')}\n" for k in expected]
        sys.stderr.writelines(difflib.unified_diff(before, after, "recorded", "observed"))
        return 1
    print(f"All {len(found)} inferred types agree with Storage.expected.")
    return 0


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("log", nargs="?", type=argparse.FileType("r"), default=sys.stdin)
    sys.exit(check(parser.parse_args().log))
