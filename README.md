# Fragment tools — extract self-contained Lean snippets from toolkit modules

Two small scripts that automate turning a toolkit module into a **single-file,
import-free Lean fragment**, which is what the platform requires when reusing
code that is not in the trusted import snapshot.

## Why this exists

The official flow is `plan_fragments.py` → `to_delivery_fragment.py --drop-header`.
Doing the same by hand is error-prone; while extracting a 2000-line fragment we
hit all of these repeatedly:

| failure mode | symptom |
|---|---|
| docstring boundary off by a few lines | `unterminated comment` or `unexpected token '/--'` |
| missing dependency | `Unknown identifier …` for a lemma defined later in the same file |
| BOM written by PowerShell | `error: expected token` on line 1 |
| non-ASCII file written with the wrong encoding | whole file corrupted |

These two scripts remove all four.

## 1. `extract_closure.py` — which declarations do I actually need?

Given one or more **root** declarations, it scans a Lean file, records the line
span of every top-level declaration, and walks the reference graph to produce
the transitive closure.

```python
roots = ["some_main_theorem"]
total = set()
for r in roots:
    total |= closure(r)
```

Output is the closure with `(name, start_line, end_line)` for each entry, plus
the total body line count — so you know the size *before* assembling.

Notes:
- It is a **textual** closure over top-level declaration names. It is
  conservative: it will pull in extra declarations if a name appears in a
  comment, but it will not miss a real dependency.
- It deliberately does not follow `import` edges; that is the job of the
  assembler's caller (see below).

## 2. `assemble_fragment.py` — emit the fragment

Takes the same `(name, start, end)` triples and writes one file:

```
import Mathlib

open …          -- whatever the source modules opened
namespace ExtractedFragment

<decl 1 verbatim>
<decl 2 verbatim>
…
end ExtractedFragment
```

The output depends only on Mathlib, so it compiles standalone and can be pasted
into a single-file deliverable.

### Practical checklist before assembling

1. **Order matters.** Emit declarations in source order (the script sorts by
   start line); a lemma must not precede what it uses.
2. **Check `/-` vs `-/` balance per span.** A quick counter over each snippet
   catches the "off by a few lines" case immediately:
   ```python
   body.count('/-') == body.count('-/')
   ```
3. **Watch for external symbols.** If a span mentions something defined in a
   *different* toolkit module (e.g. a character `phase`), either extract that
   too or supply a local definition. The affected declarations are easy to find
   by grepping the closure for the symbol.
4. **Write with Python, not PowerShell.** `Set-Content -Encoding utf8` prepends a
   BOM and Lean rejects it: use
   ```python
   open(path, "w", encoding="utf-8", newline="\n").write(text)
   ```
5. **Compile with an explicit `--tstack`.** Deeply nested tactic blocks overflow
   the default stack:
   ```
   lean --tstack=400000 fragment.lean -o fragment.olean
   ```
6. **Audit axioms** on the result: `#print axioms` must show only
   `[propext, Classical.choice, Quot.sound]`.

## Licence

Free to use under whatever the host repository uses (Apache-2.0 for the circle
toolkit). No warranty.
