import Witness

/- Exact same-bidegree control from Hillar and Johnson, *Eigenvalues of words
in two positive definite letters*, Thm 1.10 (arXiv:math/0511411). -/
namespace BMV55.HillarJohnson

def a : M3 ℤ := !![1,20,210;20,402,4240;210,4240,44903]
def b : M3 ℤ := !![36501,-3820,190;-3820,401,-20;190,-20,1]

theorem inputs_psd : RealPSD (realize a) ∧ RealPSD (realize b) := by
  constructor
  · constructor
    · ext i j
      fin_cases i <;> fin_cases j <;> rfl
    · intro v
      norm_num [dotProduct,Matrix.mulVec,Fin.sum_univ_succ,a]
      nlinarith [sq_nonneg (v 0+20*v 1+210*v 2), sq_nonneg (v 1+20*v 2), sq_nonneg (v 2)]
  · constructor
    · ext i j
      fin_cases i <;> fin_cases j <;> rfl
    · intro v
      norm_num [dotProduct,Matrix.mulVec,Fin.sum_univ_succ,b]
      nlinarith [sq_nonneg (v 2-20*v 1+190*v 0), sq_nonneg (v 1-20*v 0), sq_nonneg (v 0)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem outside_word : Matrix.trace (a*b*a^4*b^4) = -17617832833924812095724 := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem outside_alternating : Matrix.trace ((a*b)^5) = 276 := by decide

theorem outside_family_failure :
    Matrix.trace (realize a * realize b * (realize a)^4 * (realize b)^4) <
      Matrix.trace ((realize a * realize b)^5) := by
  simp only [← map_pow, ← map_mul, trace_realize, outside_word, outside_alternating]
  norm_num

#print axioms inputs_psd
#print axioms outside_word
#print axioms outside_alternating
#print axioms outside_family_failure

end BMV55.HillarJohnson
