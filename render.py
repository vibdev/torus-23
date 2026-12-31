# /// script
# dependencies = ["pypandoc-binary==1.17", "typst==0.15.2"]
# ///
"""Run uv run render.py to typeset paper.md."""

from pathlib import Path
import re
import pypandoc
import typst

root = Path(__file__).resolve().parent
text = (root / "paper.md").read_text()
text = re.sub(r"\\tag\{(\w+)\}", r"\\qquad \\text{(\1)}", text)
body = pypandoc.convert_text(
    text,
    "typst",
    format="markdown-implicit_figures",
    extra_args=["--wrap=none", "--fail-if-warnings"],
)
# Preserve the intersection and empty set glyphs in the return criterion.
body = body.replace(" sect ", " ∩ ").replace("eq.not diameter", "eq.not nothing")
body = re.sub(r"(?m)^== (?=[2-5]\.|Appendix)", "#pagebreak(weak:true)\n== ", body)
body = body.replace("table.hline()", "table.hline(stroke: .3pt + muted)")
body = body.replace("columns: 5,", "columns: (20%, 14%, 14%, 14%, 30%),")
body = re.sub(r"(?m)^- #strong\[(.*?)\] (.+)$", r"#refentry[\1][\2]", body)
body = re.sub(r"(?m)^#emph\[(Research note.*?)\]$", r"#byline[\1]", body)
body = re.sub(r"(?m)^#strong\[Abstract\.\] (.+)$", r"#summary[\1]", body)
body = body.replace("== 2.", "#set par(leading:.57em,spacing:.81em)\n== 2.")
body = body.replace("== 3.", "#set par(leading:.60em,spacing:.92em)\n== 3.")
body = body.replace("#strong[Theorem 1.]", "#v(4pt)\n#strong[Theorem 1.]")
body = body.replace("#strong[Proposition 2.]", "#v(4pt)\n#strong[Proposition 2.]")
# Keep short phrases together and let two formula-heavy lines end naturally.
for phrase in (
    "translations in measure.",
    "one side of",
    "modulo one by (7), and",
    "the #emph[same] interval",
):
    body = body.replace(phrase, phrase.replace(" ", "~"))
body = body.replace("one~side~of ", "one~side~of~")
body = body.replace("of $h alpha$ rational,", "#h(1fr)\\ of $h alpha$ rational,")
body = body.replace("we obtain $h_i alpha", "#h(1fr)\\ we obtain $h_i alpha")
body = body.replace("== 1.", "#set par(leading:.68em,spacing:1.1em)\n== 1.")
body = re.sub(
    r"(?m)^(== [45]\.)", r"#set par(leading: .72em, spacing: 1.2em)\n\1", body
)
body = body.replace(
    "== Appendix.", "#set par(leading: .63em, spacing: .88em)\n== Appendix."
)
body = re.sub(
    r"(Theorem|Remark|Conjecture|Proposition|Lemmas?|Question) (?=\d)", r"\1~", body
)
body = re.sub(
    r"\$ ([^$]*?) #h\(2em\) upright\(\"(\(\d+a?\))\"\) \$",
    r"#math.equation(block: true, numbering: n => text(size: 9pt)[\2], $\1$)",
    body,
)
assert body.count("numbering:") == 9
header = (root / "layout.typ").read_text()
doc = header + "\n" + body

pdf = typst.compile(doc.encode(), ignore_system_fonts=True)
(root / "paper.pdf").write_bytes(pdf)
