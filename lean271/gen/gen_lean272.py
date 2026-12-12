"""Generate the Lean files that split the large kernel checks of the 272 proof into parts.

The kernel keeps every intermediate result of a computation until the declaration that triggered it is
finished, so the checks are split into parts of a few seconds each (at most about 3 GB per Lean process).

Writes Folkman272/Checks/{K4a,K4b,K4,Tri,Cells}.lean and Folkman272/Blocks/{Block00..15,All}.lean.
Run from the root of the Lean project:  python3 gen/gen_lean272.py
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


def part_lines(part, size, ks):
    return '\n'.join(f'theorem {part}_{k} : {part} ({size} * {k}) {size} = true := by decide +kernel' for k in ks)


# ---------------------------------------------------------------- K4: 34 parts of 8 vertices
K4_SIZE, K4_COUNT = 8, 34
for name, ks in [('K4a', range(0, 17)), ('K4b', range(17, 34))]:
    write(f'Folkman272/Checks/{name}.lean', f'''import Folkman272.Defs

/-! Kernel evaluation of the K4 test, parts {ks[0]}–{ks[-1]} (vertices {K4_SIZE * ks[0]}–{K4_SIZE * ks[-1] + K4_SIZE - 1}). -/

namespace F272

{part_lines('k4Part', K4_SIZE, ks)}

end F272
''')
write('Folkman272/Checks/K4.lean', f'''import Folkman272.Checks.K4a
import Folkman272.Checks.K4b

/-! The K4 test holds at every vertex. -/

namespace F272

{parts_theorem('k4Parts', 'k4Part', K4_SIZE, K4_COUNT, 'All parts of the K4 test.')}
theorem k4At_eq (u : Nat) (hu : u < 272) : k4At u = true :=
  List.all_eq_true.1 (k4Parts (u / {K4_SIZE}) (by omega)) u (List.mem_range'_1.2 ⟨by omega, by omega⟩)

end F272
''')

# ---------------------------------------------------------------- triangles: 32 parts of 2 group elements
TRI_SIZE, TRI_COUNT = 2, 32
write('Folkman272/Checks/Tri.lean', f'''import Folkman272.Defs

/-! Kernel evaluation of the lifted triangles, in {TRI_COUNT} parts. -/

namespace F272

{part_lines('triPart', TRI_SIZE, range(TRI_COUNT))}

{parts_theorem('triParts', 'triPart', TRI_SIZE, TRI_COUNT, 'All parts of the lifted-triangle test.')}
theorem triAtG_eq (g : Nat) (hg : g < 64) : triAtG g = true :=
  List.all_eq_true.1 (triParts (g / {TRI_SIZE}) (by omega)) g (List.mem_range'_1.2 ⟨by omega, by omega⟩)

end F272
''')

# ---------------------------------------------------------------- cells: 15 parts of 9 rows
CELL_SIZE, CELL_COUNT = 9, 15
write('Folkman272/Checks/Cells.lean', f'''import Folkman272.Defs

/-! Kernel evaluation of the cell table, in {CELL_COUNT} parts of {CELL_SIZE} rows. -/

namespace F272

{part_lines('cellsPart', CELL_SIZE, range(CELL_COUNT))}

{parts_theorem('cellsParts', 'cellsPart', CELL_SIZE, CELL_COUNT, 'All parts of the cell test.')}
theorem cellsRow_eq (i : Nat) (hi : i < 129) :
    ((List.range 129).all fun j =>
      cell i j == (((contribs.filter fun c => c.1 == i).filter fun c => c.2.1 == j).map
        fun c => (c.2.2.1, c.2.2.2))) = true :=
  List.all_eq_true.1 (cellsParts (i / {CELL_SIZE}) (by omega)) i (List.mem_range'_1.2 ⟨by omega, by omega⟩)

end F272
''')

# ---------------------------------------------------------------- the 64 blocks, two halves each
for fi in range(16):
    lines = []
    for a in range(4 * fi, 4 * fi + 4):
        lines.append(f'theorem blockLo_{a} : blockPart {a} cert{a} 0 65 = true := by decide +kernel')
        lines.append(f'theorem blockHi_{a} : blockPart {a} cert{a} 65 64 = true := by decide +kernel')
    body = '\n'.join(lines)
    write(f'Folkman272/Blocks/Block{fi:02d}.lean', f'''import Folkman272.Defs
import Folkman272.Data.Cert{fi:02d}

/-! Kernel evaluation of the diagonal dominance test of the blocks {4 * fi}–{4 * fi + 3} (rows 0–64 and 65–128). -/

namespace F272

{body}

end F272
''')
imports = '\n'.join(f'import Folkman272.Blocks.Block{fi:02d}' for fi in range(16))
psd = '\n'.join(f'theorem psd_{a} : PSDBlock {a} := psd_of_halves blockLo_{a} blockHi_{a}' for a in range(64))
cases = '\n'.join(f'  | {a}, _ => exact psd_{a}' for a in range(64))
write('Folkman272/Blocks/All.lean', f'''import Folkman272.PSD
{imports}

/-! All 64 blocks are positive semidefinite. -/

namespace F272

{psd}

theorem allPSD (a : Nat) (ha : a < 64) : PSDBlock a := by
  match a, ha with
{cases}
  | n + 64, h => exact absurd h (by omega)

end F272
''')
print('written')
