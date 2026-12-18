"""The register of checks, the rows of TABLE.md, and the reading of paper.tex.

Each check is a function decorated with @check(identifier, what it checks, rows). A row is
(where it is printed, the value, a TeX snippet): the snippet must occur in paper.tex (whitespace
ignored), which ties each row of the table to the place in the paper that prints it.
"""
import inspect
import os
import re

HERE = os.path.dirname(os.path.abspath(__file__))
CHECKS_DIR = os.path.dirname(HERE)
ROOT = os.path.dirname(CHECKS_DIR)
# Two layouts: the working folder (paper.tex, checks/, anc/lean/) and the arXiv one (paper.tex, anc/checks/, anc/lean/).
PAPER = os.path.join(ROOT, "paper.tex")
if not os.path.exists(PAPER):
    PAPER = os.path.join(os.path.dirname(ROOT), "paper.tex")
# The Lean statement files: beside the paper (anc/lean), beside the checks on arXiv (lean), or, in the
# repository, the project's own Milton/ at the root, two folders up.
LEAN = next((p for p in (os.path.join(ROOT, "anc", "lean"), os.path.join(ROOT, "lean"), os.path.dirname(os.path.dirname(ROOT)))
             if os.path.isdir(os.path.join(p, "Milton", "Targets"))), os.path.join(ROOT, "anc", "lean"))
with open(PAPER, encoding="utf-8") as fh:
    TEX = fh.read()
TEXN = re.sub(r"\s+", "", TEX)

CHECKS = []


class Fail(Exception):
    """A check found a statement of the paper false as computed."""


def need(cond, msg):
    if not cond:
        raise Fail(msg)


class Check:
    def __init__(self, cid, what, rows, fn):
        self.cid, self.what, self.rows, self.fn = cid, what, list(rows), fn
        self.file = os.path.basename(inspect.getsourcefile(fn))
        self.func = fn.__name__


def check(cid, what, rows=()):
    def deco(fn):
        CHECKS.append(Check(cid, what, rows, fn))
        return fn
    return deco


def where_in_tex(snippet):
    """Position of the snippet in paper.tex, whitespace ignored; -1 if absent."""
    return TEXN.find(re.sub(r"\s+", "", snippet))


def table_markdown():
    rows = []
    for c in CHECKS:
        for where, value, snip in c.rows:
            rows.append((where_in_tex(snip), where, value, c))
    rows.sort(key=lambda r: (r[0], r[3].cid))
    out = ["# Every printed number and identity, and the check that recomputes it", "",
           "Rows are in the order of the paper. Run `checks/run.sh` from the folder of paper.tex; "
           "each check prints one line with its identifier. Files are in `checks/py/`.", "",
           "| Where in the paper | Value or identity | Check | Runs in |", "|---|---|---|---|"]
    for _, where, value, c in rows:
        cell_ = lambda s: s.replace("|", "\\|")
        out.append(f"| {cell_(where)} | {cell_(value)} | {c.cid} | `{c.file}` `{c.func}` |")
    return "\n".join(out) + "\n"
