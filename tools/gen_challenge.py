#!/usr/bin/env python3
"""Write the comparator challenge `MinCostFlowRandomizedNearLinear/Comparator/Challenge.lean`.

    python3 tools/gen_challenge.py            write the challenge
    python3 tools/gen_challenge.py --check    exit 1 unless it is up to date

The challenge states Theorem 1.1 with `sorry`, after every definition that the statement uses. It
imports only Mathlib, so that it can be read and checked alone. It holds:

1. Copies of the declarations in `UPSTREAM`, which are those of CSLib, cslib-frontier and PaperLib
   that the statement uses. They are read from `vendor/PaperLib` and the pinned packages under
   `.lake/packages`, so run this after Lake has fetched the dependencies. They keep their names and
   docstrings, and lose their attributes and comments.
2. The bodies of `MinCostFlowRandomizedNearLinear/Statement/{Problem,Machine,Main}.lean`, in this
   order. The body of a file is the file without its `module` line and its imports.
3. The theorem.

Each part opens a section with `@[expose] public section`, and the challenge closes it with `end`,
so that no `open` or variable of one part reaches the next. `tools/check_challenge.lean` checks that
every copy is the same as the library's declaration.
"""
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
OUT = ROOT / "MinCostFlowRandomizedNearLinear" / "Comparator" / 'Challenge.lean'
LIBRARIES = ('Mathlib', 'Cslib', 'CslibFrontier', 'TauCeti', 'PaperLib')
IMPORT = re.compile(r'^[ \t]*(?:(?:public|private|meta)[ \t]+)*import[ \t]+(?:all[ \t]+)?([\w.]+)',
                    re.M)
SECTION = '@[expose] public section\n'
# The limits of the Palomar registry for a challenge.
MAX_LINES, MAX_BYTES = 1000, 100 * 1024

# The statement files, and whether the challenge keeps their module comments.
STATEMENT = {'Problem': True, 'Machine': True, 'Main': True}

# The Mathlib modules that the declarations of `UPSTREAM` need.
MATHLIB = [
    'Mathlib.Data.Nat.Log',
    'Mathlib.Data.PFunctor.Univariate.Basic',
    'Mathlib.Probability.ProbabilityMassFunction.Constructions',
    'Mathlib.Probability.ProbabilityMassFunction.Monad',
]

# The declarations of other libraries: package, file, namespace, the `universe`, `open` and
# `variable` lines of the file that they need, and how each declaration starts, after its modifiers.
UPSTREAM = [
    ('PaperLib', 'PaperLib/Combinatorics/MatrixTree/Directed.lean', '', [],
     ['structure DirectedMultigraph ']),
    ('cslib', 'Cslib/Computability/Circuit/Signature.lean', 'Cslib.Circuits',
     ['universe v'],
     ['structure Signature ']),
    ('cslib', 'Cslib/Probability/PMF.lean', 'Cslib.Probability.PMF',
     ['open ENNReal', 'universe u v', 'variable {α : Type u} {β : Type v}'],
     ['def uniformOfFinset ', 'def uniformOfFintype ']),
    ('cslib', 'Cslib/Foundations/Data/PFunctor/Free.lean', 'PFunctor',
     ['universe u v uA uB'],
     ['inductive FreeM ']),
    ('cslib', 'Cslib/Foundations/Data/PFunctor/Free.lean', 'PFunctor.FreeM',
     ['universe u v uA uB', 'variable {P : PFunctor.{uA, uB}} {α β γ : Type*}'],
     ['instance : Pure ', 'def lift ', 'def bind ', 'instance : Bind ']),
    ('cslib', 'Cslib/Foundations/Data/PFunctor/Free/Fold.lean', 'PFunctor.FreeM',
     ['universe v uA uB', 'variable {P : PFunctor.{uA, uB}} {α β γ : Type*}'],
     ['def foldFreeM ']),
    ('cslib-frontier', 'CslibFrontier/Languages/Probabilistic/Basic.lean', 'Cslib',
     ['open Probability', "universe u u' v v' w w' x"],
     ['abbrev OracleSpec ', 'abbrev OracleComp ']),
    ('cslib-frontier', 'CslibFrontier/Languages/Probabilistic/Basic.lean', 'Cslib.OracleComp',
     ["universe u u' v v' w w' x", 'variable {ι : Type u} {spec : OracleSpec.{u, v} ι}'],
     ['def query ', 'def evalWith ']),
    ('cslib-frontier', 'CslibFrontier/Languages/Probabilistic/Semantics.lean', 'Cslib.OracleComp',
     ["universe u u' u₁ u₂ v v' w w' s",
      "variable {ι : Type u} {spec : OracleSpec.{u, v} ι} {α : Type w} {β : Type w'}"],
     ['def supportWith ', 'abbrev support ']),
    ('cslib-frontier', 'CslibFrontier/Languages/Probabilistic/Basic.lean', 'Cslib',
     ['open Probability', "universe u u' v v' w w' x"],
     ['abbrev unifSpec ', 'abbrev ProbComp ']),
    ('cslib-frontier', 'CslibFrontier/Languages/Probabilistic/Basic.lean', 'Cslib.ProbComp',
     ['open Probability', "universe u u' v v' w w' x", "variable {α : Type w} {β : Type w'}"],
     ['def unifFin ', 'def unifOracle ', 'def eval ']),
    ('cslib-frontier', 'CslibFrontier/Computability/WordRAM/Basis.lean', 'Cslib.WordRAM',
     ['open Cslib.Circuits',
      '-- The source file does not import this instance, so `2 ^ w` there is the power of core Lean.',
      'attribute [-instance] Monoid.toNPow'],
     ['structure Basis ', 'attribute [instance] Basis.decEq', 'inductive BinOp ',
      'def BinOp.eval ', 'inductive StandardOp ', 'def StandardOp.arity ', 'def StandardOp.eval ',
      'abbrev Basis.standard ', 'def Basis.restrict ']),
    ('cslib-frontier', 'CslibFrontier/Computability/WordRAM/Defs.lean', 'Cslib.WordRAM',
     ['variable {B : Basis} {r : ℕ}'],
     ['def Fits ', 'instance (w v : ℕ) : Decidable (Fits w v)', 'inductive Cond ', 'inductive Op ',
      'inductive Instr ', 'abbrev Program ', 'structure Data ']),
    ('cslib-frontier', 'CslibFrontier/Computability/WordRAM/Defs.lean', 'Cslib.WordRAM.Data',
     ['variable {B : Basis} {r : ℕ}'],
     ['def set ', 'def write ', 'def put ']),
    ('cslib-frontier', 'CslibFrontier/Computability/WordRAM/Defs.lean', 'Cslib.WordRAM',
     ['variable {B : Basis} {r : ℕ}'],
     ['structure State ', 'def Cond.Holds ', 'instance (c : Cond r) (x : Data r) : Decidable ',
      'def Op.eval ', 'inductive Outcome ', 'def step ', 'def Data.init ', 'def State.init ']),
    ('cslib-frontier', 'CslibFrontier/Computability/WordRAM/Randomized/Defs.lean', 'Cslib.WordRAM',
     ["variable {B B' : Basis} {r : ℕ}"],
     ['inductive RandCfg ']),
    ('cslib-frontier', 'CslibFrontier/Computability/WordRAM/Randomized/Defs.lean',
     'Cslib.WordRAM.RandCfg', ["variable {B B' : Basis} {r : ℕ}"],
     ['def ofOutcome ']),
    ('cslib-frontier', 'CslibFrontier/Computability/WordRAM/Randomized/Defs.lean', 'Cslib.WordRAM',
     ["variable {B B' : Basis} {r : ℕ}"],
     ['def stepRand ', 'def runRand ', 'def evalRand ', 'def RandFaultFree ']),
    ('cslib-frontier', 'CslibFrontier/Computability/WordRAM/ListOutput.lean', 'Cslib.WordRAM', [],
     ['def outputList ']),
    ('cslib-frontier', 'CslibFrontier/Computability/WordRAM/Time.lean', 'Cslib.WordRAM', [],
     ['def logWidth ']),
    ('cslib-frontier', 'CslibFrontier/Computability/WordRAM/Randomized/Expected.lean',
     'Cslib.WordRAM', ['open scoped ENNReal', 'variable {B : Basis} {r : ℕ}'],
     ['def expectedTime ']),
    ('cslib-frontier', 'CslibFrontier/Computability/WordRAM/Signed/Encoding.lean',
     'Cslib.WordRAM.Signed', [],
     ['def encode ']),
]
MODIFIERS = r'(?:@\[[^\]]*\] )?(?:noncomputable )?(?:protected )?'
URL = {'PaperLib': 'google-deepmind/formal-papers', 'cslib': 'leanprover/cslib',
       'cslib-frontier': 'cslib-community/cslib-frontier'}

HEADER = '''/-!
# Minimum-cost flow in near-linear time: the statement to be proved

This file states Theorem 1.1 of M. Hajiaghayi and M. JafariRaviz, *A Simpler Randomized Near-Linear
Time Algorithm for Minimum-Cost Flow*, with `sorry` for its proof. It imports only Mathlib and has
three parts:

1. The definitions of other libraries that the statement uses: directed multigraphs, probabilistic
   programs and the randomized word RAM. They are exact copies, with the same names but without
   their attributes, and each group names its source. All are released under the Apache 2.0 license.
2. The definitions of the statement, from `MinCostFlowRandomizedNearLinear/Statement/`: the
   minimum-cost flow problem with its certificates, the input and the output, the machine, and the
   statement. The comment before `lg` explains how the statement reads the words of the paper.
3. The theorem.

`tools/check_challenge.lean` checks that the copies are the definitions of the libraries.
-/
'''

THEOREM = '''/-! ## The theorem -/

public section

namespace MinCostFlowRandomizedNearLinear

/-- **Theorem 1.1** (Minimum-cost flow). Let `U₀, C₀, D₀ ≥ 0`. Given a directed multigraph with
`n ≥ 1` vertices and `m` arcs, integral capacities `0 ≤ u_i ≤ U₀`, integral costs `|c_i| ≤ C₀`, and
integral net inflows `|b_v| ≤ D₀`, there is a Las Vegas algorithm that finds an integral minimum-cost
feasible flow and integral certifying prices, or an infeasibility certificate, in expected
`O((n+m) log^10(n+U₀+C₀+D₀))` time. Let `B₁ = 2+n+m+U₀+C₀+D₀`. The algorithm runs on a word RAM with
words of `Θ(log B₁)` bits, and it uses `O(log^4 B₁)` random bits in expectation. -/
theorem theorem_1_1 : MinCostFlowStatement := sorry

end MinCostFlowRandomizedNearLinear
'''


def fail(msg):
    sys.exit(f'gen_challenge: {msg}')


def declaration(rel, lines, start):
    """The declaration of the file `rel` that starts with `start`, after its modifiers: its docstring
    and its lines up to the next blank line, without attributes and line comments."""
    pat = re.compile('^' + MODIFIERS + re.escape(start))
    # A declaration with nothing after its name on the line matches too.
    hits = [i for i, l in enumerate(lines) if pat.match(l + ' ')]
    if len(hits) != 1:
        fail(f'{rel} has {len(hits)} declarations that start with `{start}`')
    i = j = hits[0]
    while j < len(lines) and lines[j].strip():
        j += 1
    while i > 0 and lines[i - 1].strip():
        i -= 1
        if lines[i].rstrip().endswith('-/'):
            while not lines[i].startswith('/--'):
                i -= 1
    out = [l for l in lines[i:j] if not re.match(r'@\[[^\]]*\]$|--', l)]
    return '\n'.join(re.sub(r'^@\[[^\]]*\] ', '', l) for l in out) + '\n'


def upstream():
    """Part 1: the declarations of other libraries."""
    out, last = [f'/-! ## Definitions of other libraries -/\n\n{SECTION}'], None
    for package, rel, namespace, context, starts in UPSTREAM:
        path = (ROOT / 'vendor' if package == 'PaperLib' else ROOT / '.lake' / 'packages') / package / rel
        if not path.exists():
            fail(f'{path} not found; run `lake build` first, which fetches the packages')
        lines = path.read_text().split('\n')
        text = ''
        if rel != last:
            credit = [l for l in lines[:12] if l.startswith(('Copyright', 'Authors:'))]
            text = f'-- From `{rel}` of {URL[package]}.\n' + ''.join(f'-- {l}\n' for l in credit)
        last = rel
        if namespace:
            text += f'namespace {namespace}\n\n'
        if context:
            text += '\n'.join(context) + '\n\n'
        text += '\n'.join(declaration(rel, lines, s) for s in starts)
        out.append(text + (f'\nend {namespace}\n' if namespace else ''))
    return '\n'.join([*out, 'end\n'])


def statement(name, keep_comments):
    """The Mathlib imports and the body of a statement file. The head of the file is its `module`
    line, its imports and blank lines, and the body is the rest."""
    rel = f'MinCostFlowRandomizedNearLinear/Statement/{name}.lean'
    lines = (ROOT / rel).read_text().splitlines(keepends=True)
    i = 0
    while i < len(lines) and (lines[i].strip() in ('', 'module') or IMPORT.match(lines[i])):
        i += 1
    head, body = ''.join(lines[:i]), ''.join(lines[i:])
    if not head.startswith('module\n'):
        fail(f'{rel} does not start with `module`')
    mathlib = []
    for m in IMPORT.findall(head):
        if m.split('.')[0] == 'Mathlib':
            mathlib.append(m)
        elif (m.split('.')[0] not in LIBRARIES
              and m not in [f'MinCostFlowRandomizedNearLinear.Statement.{s}' for s in STATEMENT]):
            fail(f'{rel} imports {m}, which is neither a library module nor a statement file')
    if IMPORT.search(body):
        fail(f'{rel} has an import after its first declaration or comment')
    if body.count('\n' + SECTION) != 1:
        fail(f'{rel} does not have exactly one line `{SECTION.strip()}`')
    if not keep_comments:
        body = re.sub(r'/-!.*?-/\n\n?', '', body, flags=re.S)
    return mathlib, f'-- The body of `{rel}`.\n\n{body}\nend\n'


def challenge():
    """The text of the challenge."""
    present = {p.stem for p in (ROOT / 'MinCostFlowRandomizedNearLinear/Statement').glob('*.lean')}
    if present != set(STATEMENT):
        fail('the files of MinCostFlowRandomizedNearLinear/Statement/ are not those of STATEMENT')
    imports, parts = set(MATHLIB), []
    for name, keep_comments in STATEMENT.items():
        mathlib, body = statement(name, keep_comments)
        imports |= set(mathlib)
        parts.append(body)
    head = 'module\n\n' + ''.join(f'public import {m}\n' for m in sorted(imports))
    text = '\n'.join([head, HEADER, upstream(), '/-! ## Definitions of the statement -/\n', *parts,
                      THEOREM])
    if text.count('\n') > MAX_LINES or len(text.encode()) > MAX_BYTES:
        fail(f'the challenge is longer than {MAX_LINES} lines or {MAX_BYTES} bytes')
    return text


def main():
    if [a for a in sys.argv[1:] if a != '--check']:
        sys.exit(__doc__)
    text = challenge().encode()
    if '--check' in sys.argv:
        if not OUT.exists() or OUT.read_bytes() != text:
            fail('the challenge is not up to date; run python3 tools/gen_challenge.py')
    else:
        OUT.parent.mkdir(parents=True, exist_ok=True)
        OUT.write_bytes(text)
        print(f'wrote {OUT.relative_to(ROOT)}')


if __name__ == '__main__':
    main()
