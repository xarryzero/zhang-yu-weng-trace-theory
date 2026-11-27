"""Generate kernel-verifiable convolutions in six commuting exponents with noncommutative coefficients."""
from itertools import product, permutations
from collections import Counter
from functools import cache
from pathlib import Path
base=Path(__file__).resolve().parent.parent/'lean'
v=['d0','d1','d2','d3','d4','d5']; mats=['1','P','R','1','S','T']
def tup(l): return '('+', '.join(map(str,l))+')'
def key(d): return ''.join(map(str,d))
def mon(e): return ' * '.join(e) or '1'
def expr(c):
    return ' + '.join((('('+str(k)+' : H) * ') if k!=1 else '')+('('+mon(w)+')' if w else '1') for w,k in sorted(c.items()) if k) or '0'
@cache
def counts(d,alt):
    if not sum(d):return Counter({():1})
    dd=Counter()
    for i in range(6):
        if d[i]==0 or (alt and ((sum(d)%2==0)!=(i<3))):continue
        dd1=list(d);dd1[i]-=1
        for w,n in counts(tuple(dd1),alt).items():
            dd[((mats[i],) if i not in (0,3) else ())+w]+=n
    return dd
h="""import Words
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Tactic.NoncommRing
namespace BMV55.Mixed
noncomputable section
abbrev E := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ
abbrev Algebra6 (H : Type*) [Ring H] := AddMonoidAlgebra H E
variable {H : Type*} [Ring H]
def mono (d : E) (x : H) : Algebra6 H := AddMonoidAlgebra.single d x
def aa (P R : H) : Algebra6 H := mono (1,0,0,0,0,0) 1 + mono (0,1,0,0,0,0) P + mono (0,0,1,0,0,0) R
def bb (S T : H) : Algebra6 H := mono (0,0,0,1,0,0) 1 + mono (0,0,0,0,1,0) S + mono (0,0,0,0,0,1) T
def alt (A B : Algebra6 H) : ℕ → Algebra6 H
| 0 => 1
| n+1 => (if n%2 = 1 then A else B) * alt A B n
theorem alt_ten (A B : Algebra6 H) : alt A B 10 = (A*B)^5 := by
  norm_num [alt,pow_succ,mul_assoc]
lemma mono_at (x : H) (m d : E) (p : Algebra6 H) :
    (mono m x * p) (m+d) = x * p d :=
  AddMonoidAlgebra.single_mul_apply_aux _ _ _ _ _ fun _ _ => add_left_cancel_iff
lemma wleft (A B : Algebra6 H) (n : ℕ) : wordSum A B (n+1) 0 = A * wordSum A B n 0 := by
  cases n <;> simp [wordSum,pow_succ']
lemma wright (A B : Algebra6 H) (n : ℕ) : wordSum A B 0 (n+1) = B * wordSum A B 0 n := by
  simp [wordSum,pow_succ']
"""
h += """lemma apply_add (p q : Algebra6 H) (k : E) : (p+q) k = p k + q k := rfl
lemma spreadA (P R : H) (f : Algebra6 H) (k : E) :
 (aa P R * f) k = (mono (1,0,0,0,0,0) (1 : H) * f) k + (mono (0,1,0,0,0,0) P * f) k + (mono (0,0,1,0,0,0) R * f) k := by simp only [aa,add_mul,apply_add]
lemma spreadB (S T : H) (f : Algebra6 H) (k : E) :
 (bb S T * f) k = (mono (0,0,0,1,0,0) (1 : H) * f) k + (mono (0,0,0,0,1,0) S * f) k + (mono (0,0,0,0,0,1) T * f) k := by simp only [bb,add_mul,apply_add]
"""
for i in range(6):
    zeros=[0]*6;zeros[i]=1
    x=v.copy();x[i]='0'
    sel='.2'*i + ('.1' if i<5 else '')
    h+=f"""lemma zero{i} (x : H) (p : Algebra6 H) ({' '.join(w for w in v if w!=v[i])} : ℕ) :
  (mono {tup(zeros)} x * p) {tup(x)} = 0 := by
  apply AddMonoidAlgebra.single_mul_apply_of_not_exists_add
  rintro ⟨d, eq⟩
  have ho := congrArg (fun z : E => z{sel}) eq
  change 0 = 1 + _ at ho
  omega
"""
    x=v.copy();x[i]=x[i]+'+1'
    h+=f"""lemma succ{i} (x : H) (p : Algebra6 H) ({' '.join(v)} : ℕ) :
  (mono {tup(zeros)} x * p) {tup(x)} = x * p {tup(v)} := by
  simpa only [Prod.mk_add_mk,zero_add,add_comm 1] using mono_at x {tup(zeros)} {tup(v)} p
"""
h+='end\nend BMV55.Mixed\n'
(base/'ZYWThresholdSeries.lean').write_text(h,encoding='utf8')
lim=(3,1,1,3,1,1); states=sorted(product(*(range(n+1) for n in lim)),key=sum)
for alt in [False,True]:
  name='Alt' if alt else 'Mean'
  mod='ZYWThreshold'+name
  h=f'import ZYWThresholdSeries\nnamespace BMV55.Mixed\nnoncomputable section\nset_option linter.unreachableTactic false\nset_option linter.unusedTactic false\nset_option maxHeartbeats 2000000\nvariable {{H : Type*}} [Ring H] (P R S T : H)\n'
  for d in states:
    n,m,N=sum(d[:3]),sum(d[3:]),sum(d)
    if alt and n!=N//2:continue
    fn=f'alt (aa P R) (bb S T) {N}' if alt else f'wordSum (aa P R) (bb S T) {n} {m}'
    c=counts(d,alt)
    h+=f'{"theorem" if d==lim else "private lemma"} {name.lower()}{key(d)} :\n  ({fn}) {tup(d)} = {expr(c)} := by\n'
    if N==0:
      h+='  simp only [alt,wordSum,pow_zero]\n'; h+=f'  change (AddMonoidAlgebra.single (0 : E) (1 : H)) (0 : E) = 1\n  simp [AddMonoidAlgebra.single]\n';continue
    if alt:
      which='aa' if N%2==0 else 'bb'
      st=0 if N%2==0 else 3
      h+=f'  change ({which} {"P R" if st==0 else "S T"} * alt (aa P R) (bb S T) {N-1}) _ = _\n'
      inds=list(range(st,st+3))
    else:
      inds=list(range(0 if n else 3,6 if m else 3))
      if n and m: h+=f'  rw [wordSum]\n  change (aa P R * wordSum (aa P R) (bb S T) {n-1} {m} + bb S T * wordSum (aa P R) (bb S T) {n} {m-1}) _ = _\n'
      else: h+='  rw ['+('wleft' if n else 'wright')+']\n'
    lemmas=['spreadA','spreadB','apply_add']
    for i in inds:lemmas.append(('succ' if d[i] else 'zero')+str(i))
    for i in inds:
      if d[i]:
        p=list(d);p[i]-=1
        lemmas.append(name.lower()+key(p))
    h+='  simp only ['+', '.join(lemmas+['one_mul','mul_zero','add_zero','zero_add'])+']\n  all_goals noncomm_ring\n'
  (base/(mod+'.lean')).write_text(h+'end\nend BMV55.Mixed\n',encoding='utf8')






h="""import ZYWThreshold
namespace BMV55.Threshold
noncomputable section
set_option maxHeartbeats 1200000
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
"""
def trword(w):
    terms=[]
    for i in product(range(3),repeat=4):
        edges=list(zip(w,i,i[1:]+i[:1]))
        if any((j!=k or (j<1 if a=='P' else j<2)) for a,j,k in edges if a in 'PR'):continue
        terms.append(' * '.join(f'{a} {j} {k}' for a,j,k in sorted(edges) if a in 'ST'))
    return ' + '.join(terms) or '0'
for it in permutations('PRST'):
    name='tr'+''.join(it)
    h+=f"""lemma {name} (S T : M3 ℝ) : Matrix.trace ({mon(it)}) =
  {trword(it)} := by
  simp [P,R,Matrix.trace,Matrix.diag,Matrix.mul_apply,Matrix.vecMul,Matrix.mulVec,dotProduct,Fin.sum_univ_succ] <;> ring
"""
for k in sorted(set(counts(lim,True).values()) | set(counts(lim,False).values())):
    h+=f"""lemma scalar{k} (M : M3 ℝ) : Matrix.trace (({k} : M3 ℝ) * M) = ({k}:ℝ) * Matrix.trace M := by
  have h : ({k} : M3 ℝ) * M = ({k} : ℕ) • M := (nsmul_eq_mul _ _).symm
  rw [h, Matrix.trace_smul, nsmul_eq_mul]
  all_goals norm_num
"""
(base/'ZYWThresholdTraces.lean').write_text(h+'end\nend BMV55.Threshold\n',encoding='utf8')
h="""import ZYWThresholdMean
import ZYWThresholdAlt
import ZYWThresholdTraces
namespace BMV55.Threshold
noncomputable section
open BMV55.Mixed
/-- Coefficient of a₀³a₁a₂b₀³b₁b₂ in the trace of the balanced word mean
minus the alternating trace; coefficients live in the ring of matrices. -/
def mixedCoeff (P R S T : M3 ℝ) : ℝ :=
  Matrix.trace ((wordSum (aa P R) (bb S T) 5 5) (3,1,1,3,1,1))/252 -
    Matrix.trace (((aa P R * bb S T)^5) (3,1,1,3,1,1))
theorem mixed_projector_entries (S T : M3 ℝ) :
 mixedCoeff P R S T = (100/3 : ℝ)*(S 0 2*T 2 0 + S 2 0*T 0 2) := by
  unfold mixedCoeff
  rw [mean311311, ← alt_ten, alt311311]
  simp only [Matrix.trace_add, """
h+=', '.join('scalar'+str(k) for k in sorted(set(counts(lim,True).values()) | set(counts(lim,False).values())))+', '+', '.join('tr'+''.join(w) for w in permutations('PRST'))+']\n  ring\n'
h+="""
lemma S_symm (t : ℝ) : (S t).transpose = S t := by
  have h : P.transpose = P := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  simp only [S, Matrix.transpose_mul, Matrix.transpose_transpose, h, mul_assoc]
lemma T_symm (t : ℝ) : (T t).transpose = T t := by
  have h : R.transpose = R := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  simp only [T, Matrix.transpose_mul, Matrix.transpose_transpose, h, mul_assoc]
theorem reflection_threshold (t : ℝ) : mixedCoeff P R (S t) (T t) = value t := by
  have hs := congrFun (congrFun (S_symm t) 0) 2
  have ht := congrFun (congrFun (T_symm t) 0) 2
  change S t 2 0 = S t 0 2 at hs
  change T t 2 0 = T t 0 2 at ht
  rw [mixed_projector_entries,hs,ht,← reflection_entry_formula]
  ring
theorem coefficient_nonnegative_iff (t : ℝ) :
  0 ≤ mixedCoeff P R (S t) (T t) ↔ t = 0 ∨ 2 ≤ t^2 := by
  rw [reflection_threshold,value_nonneg_iff]
end
end BMV55.Threshold
"""
(base/'ZYWThresholdResult.lean').write_text(h,encoding='utf8')

