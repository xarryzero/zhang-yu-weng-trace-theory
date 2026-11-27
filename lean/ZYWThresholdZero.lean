import ZYWThresholdEvaluation
import Mathlib.Data.Nat.Choose.Basic
namespace BMV55.Threshold
noncomputable section
open BMV55.Mixed
set_option linter.unnecessarySeqFocus false
theorem wordSum_commuting {H : Type*} [Ring H] (A B : H) (hc : Commute A B) :
  ∀ n m, wordSum A B n m = (n+m).choose n • (A^n*B^m)
  | 0,m => by simp [wordSum]
  | n+1,0 => by simp [wordSum]
  | n+1,m+1 => by
    rw [wordSum, wordSum_commuting A B hc n (m+1), wordSum_commuting A B hc (n+1) m]
    have ha : A*(A^n*B^(m+1)) = A^(n+1)*B^(m+1) := by rw [pow_succ' A n, mul_assoc]
    have hb : B*(A^(n+1)*B^m) = A^(n+1)*B^(m+1) := by
      rw [← mul_assoc, ← (hc.pow_left (n+1)).eq, mul_assoc, ← pow_succ']
    rw [mul_smul_comm, mul_smul_comm, ha, hb, ← add_nsmul]
    have eq : n+1+(m+1) = (n+(m+1))+1 := by omega
    rw [eq,Nat.choose_succ_succ']
    congr 3
    omega
lemma commuting_monos {H : Type*} [Ring H] (k l : E) {a b : H} (h : Commute a b) :
  Commute (mono k a) (mono l b) := by
  unfold Commute SemiconjBy mono at *
  rw [AddMonoidAlgebra.single_mul_single,AddMonoidAlgebra.single_mul_single,h,add_comm]
lemma ordered_reflection_zero_commutes : Commute (aa P R) (bb (S 0) (T 0)) := by
  have hs : S 0=P := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [S,q,denom,P,Matrix.mul_apply,Fin.sum_univ_succ,smul_eq_mul, Matrix.vecMul, dotProduct]
  have ht : T 0=P-R := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [T,q,denom,P,R,Matrix.mul_apply,Fin.sum_univ_succ,smul_eq_mul, Matrix.vecMul, dotProduct]
  have hp : Commute P R := by
    unfold Commute SemiconjBy
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [P,R,Matrix.mul_apply,Fin.sum_univ_succ]
  rw [hs,ht]
  unfold aa bb
  repeat' apply Commute.add_left
  all_goals repeat' apply Commute.add_right
  all_goals apply commuting_monos
  all_goals first | exact Commute.one_left _ | exact Commute.one_right _ | exact Commute.refl _ |
    exact hp.symm | exact (Commute.refl P).sub_right hp | exact hp.symm.sub_right (Commute.refl R)
theorem zero_all_coefficients (k : E) : gapCoeff 0 k = 0 := by
  unfold gapCoeff
  have hc := ordered_reflection_zero_commutes
  rw [wordSum_commuting _ _ hc,hc.mul_pow]
  have hN : (5+5).choose 5 = 252 := by decide
  rw [hN]
  change Matrix.trace ((252 : ℕ) • ((aa P R ^ 5 * bb (S 0) (T 0) ^ 5) k)) / 252 - _ = 0
  rw [Matrix.trace_smul, nsmul_eq_mul]
  norm_num
#print axioms zero_all_coefficients
end
end BMV55.Threshold

