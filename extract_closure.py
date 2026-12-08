"""Extract a self-contained dependency closure from KloostermanDispersionKit."""
import io
import re

SRC = r"C:\Users\19260\goldbach-work\work\toolkit\KloostermanDispersionKit.lean"
lines = io.open(SRC, encoding="utf-8").read().splitlines()

DECL = re.compile(r"^(?:private\s+)?(?:theorem|lemma|def|noncomputable def|abbrev|structure|instance)\s+(\w+)")
STOP = re.compile(r"^(?:theorem|lemma|def|noncomputable def|private|end|section|namespace|structure|instance|@\[)\b")

decls = {}
for i, l in enumerate(lines):
    m = DECL.match(l)
    if not m:
        continue
    name = m.group(1)
    end = len(lines)
    for j in range(i + 1, len(lines)):
        if STOP.match(lines[j]):
            end = j
            break
    decls[name] = (i, end)

print("local declarations:", len(decls))


def closure(root):
    seen, stack = set(), [root]
    while stack:
        n = stack.pop()
        if n in seen or n not in decls:
            continue
        seen.add(n)
        s, e = decls[n]
        body = "\n".join(lines[s:e])
        for other in decls:
            if other != n and other not in seen and re.search(r"\b" + re.escape(other) + r"\b", body):
                stack.append(other)
    return seen


roots = ["kloostermanSum_norm_le_prime"]
total = set()
for r in roots:
    total |= closure(r)

lin = sorted(decls[n] for n in total)
print("closure size:", len(total), "declarations")
print("line span:", lin[0][0] + 1, "..", lin[-1][1])
print("total body lines:", sum(e - s for s, e in lin))
print()
for n in sorted(total, key=lambda x: decls[x][0]):
    s, e = decls[n]
    print("  %-52s %4d..%4d (%d)" % (n, s + 1, e, e - s))
