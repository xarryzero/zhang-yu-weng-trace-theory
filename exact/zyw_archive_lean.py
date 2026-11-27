"""Encode every archived integer into an exact Lean natural numeral; validate the round trip."""
from pathlib import Path
import gzip, json, sys

root = Path(__file__).resolve().parent.parent
data = json.loads(gzip.decompress((root/'exact/reflection-words.json.gz').read_bytes()))
blocks = data['blocks']
base = 2**30
src = ['''import Mathlib.Data.Fin.Basic
namespace BMV55.Archive55
set_option maxRecDepth 20000
set_option maxHeartbeats 20000000

/-- The base is 2^30. Rows are stored least significant coefficient first.
A cyclic class has eleven consecutive powers, each with 21 rows and 21 columns. -/
def base : Nat := 1073741824

def digit (p j : Nat) : Nat := (p / base^j) % base

def posCount : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, x => (if x % base = 0 then 0 else 1) + posCount n (x / base)

/-- Every nonzero coefficient is at least four and fits in the recorded width. -/
def checkRow : Nat → Nat → Bool
  | 0, x => x == 0
  | n+1, x =>
      let d := x % base
      (d == 0 || decide (4 ≤ d ∧ d ≤ 653639680)) && checkRow n (x / base)

def score (r : List Nat) : Nat := (r.map (posCount 21)).sum
''']
for i in range(26):
    packed = []
    raw = []
    for b in blocks:
        for r in b[i]:
            assert all(type(x) is int and 0 <= x < base for x in r)
            value = sum(x << (30*j) for j,x in enumerate(r))
            assert [(value >> (30*j)) % base for j in range(21)] == r
            packed.append(value)
            raw += r
    assert len(packed)==231
    ls = ',\n    '.join(','.join(str(p) for p in packed[j:j+6]) for j in range(0,len(packed),6))
    src += [f'def block{i:02d} : List Nat := [\n    {ls}]\n',
            f'theorem verified{i:02d} : block{i:02d}.length = 231 ∧ score block{i:02d} = {sum(x>0 for x in raw)} ∧ block{i:02d}.all (checkRow 21) = true := by decide\n']
bl = ','.join(f'block{i:02d}' for i in range(26))
counts=[sum(x>0 for b in blocks for r in b[i] for x in r) for i in range(26)]
src += [f'def classes : List (List Nat) := [{bl}]\n',
        'theorem class_count : classes.length = 26 := rfl\n',
        'def block (i : Fin 26) := classes[i.val]\n',
        'def coeff (i : Fin 26) (k : Fin 11) (a b : Fin 21) : Nat :=\n  digit ((block i)[k.val * 21 + a.val]?.getD 0) b.val\n',
        f'theorem class_scores : classes.map score = [{",".join(map(str,counts))}] := by\n  simp only [classes, List.map_cons,List.map_nil,'+',\n    '.join(f'verified{i:02d}.2.1' for i in range(26))+']\n',
        'theorem positive_count : (classes.map score).sum = 77468 := by rw [class_scores]; decide\n',
        'theorem nonzero_classes : ((classes.map score).filter (· != 0)).length = 25 := by rw [class_scores]; decide\n',
        'theorem class_widths : classes.map List.length = List.replicate 26 231 := by\n  rfl\n',
        'theorem slots : (classes.map List.length).sum * 21 = 126126 := by rw [class_widths]; decide\n',
        'end BMV55.Archive55']
(root/'lean/ZYWWordsArchive.lean').write_text('\n'.join(src),encoding='utf8')
print('Round-tripped all 126126 slots; generated exact Lean numeral tables.')
