import ZYWThresholdMean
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
  simp only [Matrix.trace_add, scalar5, scalar15, scalar35, scalar4200, trPRST, trPRTS, trPSRT, trPSTR, trPTRS, trPTSR, trRPST, trRPTS, trRSPT, trRSTP, trRTPS, trRTSP, trSPRT, trSPTR, trSRPT, trSRTP, trSTPR, trSTRP, trTPRS, trTPSR, trTRPS, trTRSP, trTSPR, trTSRP]
  ring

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
