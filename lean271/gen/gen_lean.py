"""Generate the Lean files that split the large kernel checks into parts.

The kernel keeps every intermediate result of a computation until the declaration that triggered it is
finished, so one large `decide +kernel` can need several GB of memory.  Splitting a check into parts of a
few seconds each keeps every Lean process below about 1.5 GB.

Writes Folkman288/Checks/{K4a,K4b,K4,Tri}.lean and Folkman288/Blocks/{Block00..15,All}.lean.
Run from the root of the Lean project:  python3 gen/gen_lean.py
"""
import os

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


def write(rel, text):
    path = os.path.join(ROOT, rel)
    os.makedirs(os.path.dirname(path), exist_ok=True)
    with open(path, 'w') as f:
        f.write(text)


def parts_theorem(name, part, size, count, what):
    """`name : ∀ k < count, part (size * k) size = true`, by cases on `k` (pure core Lean)."""
    lines = [f'/-- {what} -/',
             f'theorem {name} (k : Nat) (hk : k < {count}) : {part} ({size} * k) {size} = true := by',
             '  match k, hk with']
    for k in range(count):
        lines.append(f'  | {k}, _ => exact {part}_{k}')
    lines.append(f'  | n + {count}, h => exact absurd h (by omega)')
    return '\n'.join(lines) + '\n'


# ---------------------------------------------------------------- K4: 32 parts of 9 vertices
K4_SIZE, K4_COUNT = 9, 32
halves = [range(0, 16), range(16, 32)]
for name, ks in zip(['K4a', 'K4b'], halves):
    body = '\n'.join(f'theorem k4Part_{k} : k4Part ({K4_SIZE} * {k}) {K4_SIZE} = true := by decide +kernel'
                     for k in ks)
    write(f'Folkman288/Checks/{name}.lean', f'''import Folkman288.Defs

/-! Kernel evaluation of the K4 test, parts {ks[0]}–{ks[-1]} (vertices {K4_SIZE * ks[0]}–{K4_SIZE * ks[-1] + K4_SIZE - 1}). -/

namespace F288

{body}

end F288
''')
write('Folkman288/Checks/K4.lean', f'''import Folkman288.Checks.K4a
import Folkman288.Checks.K4b

/-! The K4 test holds at every vertex. -/

namespace F288

{parts_theorem('k4Parts', 'k4Part', K4_SIZE, K4_COUNT, 'All parts of the K4 test.')}
theorem k4At_eq (u : Nat) (hu : u < 288) : k4At u = true :=
  List.all_eq_true.1 (k4Parts (u / {K4_SIZE}) (by omega)) u (List.mem_range'_1.2 ⟨by omega, by omega⟩)

end F288
''')

# ---------------------------------------------------------------- triangles: 32 parts of 8 group elements
TRI_SIZE, TRI_COUNT = 8, 32
body = '\n'.join(f'theorem triPart_{k} : triPart ({TRI_SIZE} * {k}) {TRI_SIZE} = true := by decide +kernel'
                 for k in range(TRI_COUNT))
write('Folkman288/Checks/Tri.lean', f'''import Folkman288.Defs

/-! Kernel evaluation of `triCheck` and of the lifted triangles, in {TRI_COUNT} parts. -/

namespace F288

theorem triCheck_eq : triCheck = true := by decide +kernel

{body}

{parts_theorem('triParts', 'triPart', TRI_SIZE, TRI_COUNT, 'All parts of the lifted-triangle test.')}
theorem triAtG_eq (g : Nat) (hg : g < 256) : triAtG g = true :=
  List.all_eq_true.1 (triParts (g / {TRI_SIZE}) (by omega)) g (List.mem_range'_1.2 ⟨by omega, by omega⟩)

end F288
''')

# ---------------------------------------------------------------- the 256 block certificates
for f in range(16):
    lo = 16 * f
    body = '\n'.join(f'theorem block{a}_ok : blockOK {a} cert{a} = true := by decide +kernel'
                     for a in range(lo, lo + 16))
    write(f'Folkman288/Blocks/Block{f:02d}.lean', f'''import Folkman288.Defs
import Folkman288.Data.Cert{f:02d}

/-! Kernel checks of the block certificates {lo}–{lo + 15}. -/

namespace F288

{body}

end F288
''')

imports = '\n'.join(f'import Folkman288.Blocks.Block{f:02d}' for f in range(16))
lemmas = []
for f in range(16):
    lo = 16 * f
    cases = '\n'.join(f'  · exact psd_of_blockOK {a} cert{a} block{a}_ok' for a in range(lo, lo + 16))
    lemmas.append(f'theorem psd_{f:02d} (a : Nat) (h1 : {lo} ≤ a) (h2 : a < {lo + 16}) : PSDBlock a := by\n'
                  f'  interval_cases a\n{cases}\n')
chain = ['theorem allPSD : ∀ a < 256, PSDBlock a := by', '  intro a ha']
for f in range(15):
    hi = 16 * (f + 1)
    chain.append(f'  rcases Nat.lt_or_ge a {hi} with h{f} | h{f}')
    chain.append(f'  · exact psd_{f:02d} a (by omega) h{f}')
chain.append('  exact psd_15 a (by omega) ha')
write('Folkman288/Blocks/All.lean', f'''import Mathlib.Tactic.IntervalCases
import Folkman288.PSD
{imports}

/-! All 256 blocks are positive semidefinite. -/

namespace F288

{chr(10).join(lemmas)}
{chr(10).join(chain)}

end F288
''')
print('written')
