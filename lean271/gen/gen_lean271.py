"""Write the index file and the kernel check modules of the Lean proof Fe(3,3;4) <= 271.

Usage (from the root of the Lean project):  python3 gen/gen_lean271.py
Writes Folkman271/Data/Index.lean and Folkman271/Checks/*.lean.
"""
import os
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
D = os.path.join(ROOT, 'Folkman271')
DS = [1, 2, 3, 4, 6, 12]
def write(rel, body):
    p = os.path.join(D, rel)
    os.makedirs(os.path.dirname(p), exist_ok=True)
    with open(p, 'w') as f: f.write(body)

# ---------------------------------------------------------------- index of the data
L = ['import Folkman271.Tile\n'] + [f'import Folkman271.Data.Cert{d}\nimport Folkman271.Data.Bounds{d}\n' for d in DS]
L.append('\n/-! Index of the certificate data: `bdList d a`, `Ulist d a b`, `Dllist d a` for the blocks\n'
         '`d = 1, 2, 3, 4, 6, 12` and the groups `a, b < 12`. -/\n\nnoncomputable section\n\nnamespace F271\n\n')
for d in DS:
    L.append(f'def bdAll{d} : List (List Nat) := [' + ', '.join(f'bd{d}_{a}' for a in range(12)) + ']\n')
    L.append(f'def UAll{d} : List (List (List Nat)) := [\n  ' + ',\n  '.join(
        '[' + ', '.join(f'U{d}_{a}_{b}' for b in range(12)) + ']' for a in range(12)) + ']\n')
    L.append(f'def DlAll{d} : List (List Nat) := [' + ', '.join(f'Dl{d}_{a}' for a in range(12)) + ']\n\n')
def disp(name, args, body):
    s = f'def {name} ({args}) : '
    return s
L.append('/-- The configuration of the block certificate `d`. -/\n'
         'def cfg (d : Nat) : Cfg :=\n  match d with\n' +
         ''.join(f'  | {d} => C{d}\n' for d in DS[:-1]) + '  | _ => C12\n\n')
L.append('/-- The data of the rows of group `a` of the block certificate `d`. -/\n'
         'def bdList (d a : Nat) : List Nat :=\n  match d with\n' +
         ''.join(f'  | {d} => nthL bdAll{d} a\n' for d in DS[:-1]) + '  | _ => nthL bdAll12 a\n\n')
L.append('/-- The bounds of the tile `(a, b)` of the block certificate `d`. -/\n'
         'def Ulist (d a b : Nat) : List Nat :=\n  match d with\n' +
         ''.join(f'  | {d} => nthL (nthLL UAll{d} a) b\n' for d in DS[:-1]) + '  | _ => nthL (nthLL UAll12 a) b\n\n')
L.append('/-- The diagonal bounds of the group `a` of the block certificate `d`. -/\n'
         'def Dllist (d a : Nat) : List Nat :=\n  match d with\n' +
         ''.join(f'  | {d} => nthL DlAll{d} a\n' for d in DS[:-1]) + '  | _ => nthL DlAll12 a\n\n')
L.append('end F271\n')
write('Data/Index.lean', ''.join(L))

# ---------------------------------------------------------------- small checks
write('Checks/Basic.lean', '''import Folkman271.Defs

/-! Kernel evaluation of the small checks: symmetry and loops of the adjacency matrix, the triangle
table and the budget of Lemma 3. -/

namespace F271

theorem symCheck_eq : symCheck = true := by decide +kernel

theorem irreflCheck_eq : irreflCheck = true := by decide +kernel

theorem triCheck_eq : triCheck = true := by decide +kernel

theorem budgetCheck_eq : budgetCheck = true := by decide +kernel

end F271
''')
for part, rng in (('a', range(0, 17)), ('b', range(17, 34))):
    write(f'Checks/K4{part}.lean', 'import Folkman271.Defs\n\n'
          f'/-! Kernel evaluation of the K4 test, parts {rng[0]}–{rng[-1]} (vertices {8 * rng[0]}–{8 * rng[-1] + 7}). -/\n\n'
          'namespace F271\n\n' + ''.join(f'theorem k4Part_{k} : k4Part (8 * {k}) 8 = true := by decide +kernel\n' for k in rng) +
          '\nend F271\n')
write('Checks/K4.lean', 'import Folkman271.Checks.K4a\nimport Folkman271.Checks.K4b\n\n'
      '/-! The K4 test holds at every vertex. -/\n\nnamespace F271\n\n'
      '/-- All parts of the K4 test. -/\ntheorem k4Parts (k : Nat) (hk : k < 34) : k4Part (8 * k) 8 = true := by\n'
      '  match k, hk with\n' + ''.join(f'  | {k}, _ => exact k4Part_{k}\n' for k in range(34)) +
      '  | n + 34, h => exact absurd h (by omega)\n\n'
      'theorem k4At_eq (u : Nat) (hu : u < 271) : k4At u = true :=\n'
      '  List.all_eq_true.1 (k4Parts (u / 8) (by omega)) u (List.mem_range\'_1.2 ⟨by omega, by omega⟩)\n\nend F271\n')
# Each check file is kept small: the kernel keeps the intermediate results of a computation until the
# theorem is finished, and a Lean process does not return all of that memory before it exits, so a file
# with many large checks needs several GB.  With the split below no file needs more than about 2.6 GB,
# so four parallel jobs fit in 16 GB.
for q in range(4):
    rng = range(3 * q, 3 * q + 3)
    write(f'Checks/Tri{q}.lean', 'import Folkman271.Defs\n\n'
          f'/-! Kernel evaluation of the lifted triangles, group elements {rng[0]}–{rng[-1]}. -/\n\n'
          'namespace F271\n\n' + ''.join(f'theorem triAtG_{g} : triAtG {g} = true := by decide +kernel\n' for g in rng) +
          '\nend F271\n')
write('Checks/Tri.lean', ''.join(f'import Folkman271.Checks.Tri{q}\n' for q in range(4)) + '\n'
      '/-! All lifted triangles are triangles of G271. -/\n\nnamespace F271\n\n'
      'theorem triAtG_eq (g : Nat) (hg : g < 12) : triAtG g = true := by\n  match g, hg with\n' +
      ''.join(f'  | {g}, _ => exact triAtG_{g}\n' for g in range(12)) + '  | n + 12, h => exact absurd h (by omega)\n\nend F271\n')
for q in range(6):
    write(f'Checks/Cells{q}.lean', 'import Folkman271.Defs\n\n'
          f'/-! Kernel evaluation of the cell table, row groups {2 * q} and {2 * q + 1} (57 rows each). -/\n\n'
          'namespace F271\n\n' +
          ''.join(f'theorem cellsOK_{a} : cellsOK {a} = true := by decide +kernel\n' for a in (2 * q, 2 * q + 1)) +
          '\nend F271\n')
write('Checks/Cells.lean', ''.join(f'import Folkman271.Checks.Cells{q}\n' for q in range(6)) + '\n'
      '/-! The cell table, one part for each group of 57 rows. -/\n\nnamespace F271\n\n'
      'theorem cellsOK_eq (a : Nat) (ha : a < 12) : cellsOK a = true := by\n  match a, ha with\n' +
      ''.join(f'  | {a}, _ => exact cellsOK_{a}\n' for a in range(12)) + '  | n + 12, h => exact absurd h (by omega)\n\nend F271\n')

# ---------------------------------------------------------------- two small checks
write('Checks/Misc.lean', '''import Folkman271.Data.Index

/-! Two small kernel checks: the lengths of the data lists, and a bound on the packed block entries
(no digit of `bPk` overflows). -/

noncomputable section

namespace F271

/-- Every data list has at most 683 items. -/
def lenCheck : Bool :=
  [1, 2, 3, 4, 6, 12].all fun d => (List.range 12).all fun a => Nat.ble (bdList d a).length 683

theorem lenCheck_eq : lenCheck = true := by decide +kernel

/-- The packed block entries of a row (with `s² = 2^18`) fit in a digit. -/
def cellBoundCheck : Bool :=
  (List.range 683).all fun i =>
    Nat.blt (lsum (fun code => 3 * (code / 16384) * 262144) (nthL (cellsOf (i / 57)) (i % 57)) +
      2 * dOf i * 262144) X

theorem cellBoundCheck_eq : cellBoundCheck = true := by decide +kernel

end F271
''')

# ---------------------------------------------------------------- tiles
TILE_FILES = {1: 1, 2: 1, 3: 1, 4: 1, 6: 1, 12: 6}   # number of files for the 12 tiles of a row group
def tile_thm(d, a, b):
    return (f'theorem tile_{d}_{a}_{b} : tileOK (cfg {d}) (g0 {a}) (g1 {a}) (g0 {b}) (g1 {b}) (bdList {d} {a}) '
            f'(bdList {d} {b}) (cellsOf {a}) (Ulist {d} {a} {b}) (Dllist {d} {a}) = true := by decide +kernel\n')
for d in DS:
    for a in range(12):
        nf = TILE_FILES[d]
        if nf == 1:
            body = ['import Folkman271.Data.Index\n\n'
                    f'/-! Kernel evaluation of the tiles of the rows of group {a} of the block certificate d = {d}. -/\n\n'
                    'namespace F271\n\n']
            body += [tile_thm(d, a, b) for b in range(12)]
        else:
            per = 12 // nf
            for q in range(nf):
                bs = range(per * q, per * q + per)
                write(f'Checks/T{d}_{a}_{q}.lean', 'import Folkman271.Data.Index\n\n'
                      f'/-! Kernel evaluation of the tiles {bs[0]}–{bs[-1]} of the rows of group {a} of the block certificate '
                      f'd = {d}. -/\n\nnamespace F271\n\n' + ''.join(tile_thm(d, a, b) for b in bs) + '\nend F271\n')
            body = [''.join(f'import Folkman271.Checks.T{d}_{a}_{q}\n' for q in range(nf)) + '\n'
                    f'/-! The tiles and the row bound of the rows of group {a} of the block certificate d = {d}. -/\n\n'
                    'namespace F271\n']
        body.append(f'\ntheorem bound_{d}_{a} : boundOK (Ulist {d} {a}) (Dllist {d} {a}) = true := by decide +kernel\n\n')
        body.append(f'theorem tiles_{d}_{a} (b : Nat) (hb : b < 12) : tileOK (cfg {d}) (g0 {a}) (g1 {a}) (g0 b) (g1 b) '
                    f'(bdList {d} {a}) (bdList {d} b) (cellsOf {a}) (Ulist {d} {a} b) (Dllist {d} {a}) = true := by\n'
                    '  match b, hb with\n' + ''.join(f'  | {b}, _ => exact tile_{d}_{a}_{b}\n' for b in range(12)) +
                    '  | n + 12, h => exact absurd h (by omega)\n\nend F271\n')
        write(f'Checks/T{d}_{a}.lean', ''.join(body))
    write(f'Checks/Tiles{d}.lean', ''.join(f'import Folkman271.Checks.T{d}_{a}\n' for a in range(12)) +
          f'\n/-! All tiles and row bounds of the block certificate d = {d}. -/\n\nnamespace F271\n\n'
          f'theorem tiles_{d} (a b : Nat) (ha : a < 12) (hb : b < 12) : tileOK (cfg {d}) (g0 a) (g1 a) (g0 b) (g1 b) '
          f'(bdList {d} a) (bdList {d} b) (cellsOf a) (Ulist {d} a b) (Dllist {d} a) = true := by\n'
          '  match a, ha with\n' + ''.join(f'  | {a}, _ => exact tiles_{d}_{a} b hb\n' for a in range(12)) +
          '  | n + 12, h => exact absurd h (by omega)\n\n'
          f'theorem bounds_{d} (a : Nat) (ha : a < 12) : boundOK (Ulist {d} a) (Dllist {d} a) = true := by\n'
          '  match a, ha with\n' + ''.join(f'  | {a}, _ => exact bound_{d}_{a}\n' for a in range(12)) +
          '  | n + 12, h => exact absurd h (by omega)\n\nend F271\n')
write('Checks/Tiles.lean', ''.join(f'import Folkman271.Checks.Tiles{d}\n' for d in DS) +
      '\n/-! All tiles and row bounds of the six block certificates. -/\n\nnamespace F271\n\n'
      '/-- The six block certificates. -/\ndef dList : List Nat := [1, 2, 3, 4, 6, 12]\n\n'
      'theorem tiles_all {d : Nat} (hd : d ∈ dList) (a b : Nat) (ha : a < 12) (hb : b < 12) :\n'
      '    tileOK (cfg d) (g0 a) (g1 a) (g0 b) (g1 b) (bdList d a) (bdList d b) (cellsOf a) (Ulist d a b)\n'
      '      (Dllist d a) = true := by\n'
      '  simp only [dList, List.mem_cons, List.not_mem_nil, or_false] at hd\n'
      '  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl\n' +
      ''.join(f'  · exact tiles_{d} a b ha hb\n' for d in DS) +
      '\ntheorem bounds_all {d : Nat} (hd : d ∈ dList) (a : Nat) (ha : a < 12) :\n'
      '    boundOK (Ulist d a) (Dllist d a) = true := by\n'
      '  simp only [dList, List.mem_cons, List.not_mem_nil, or_false] at hd\n'
      '  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl\n' +
      ''.join(f'  · exact bounds_{d} a ha\n' for d in DS) + '\nend F271\n')
print('ok')
