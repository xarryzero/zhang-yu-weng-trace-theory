import ZYWThreshold
namespace BMV55.Threshold
noncomputable section
set_option maxHeartbeats 1200000
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
lemma trPRST (S T : M3 ℝ) : Matrix.trace (P * R * S * T) =
  S 2 0 * T 0 2 + S 2 1 * T 1 2 + S 2 2 * T 2 2 := by
  simp [P,R,Matrix.trace,Matrix.diag,Matrix.mul_apply,Matrix.vecMul,Matrix.mulVec,dotProduct,Fin.sum_univ_succ] <;> ring
lemma trPRTS (S T : M3 ℝ) : Matrix.trace (P * R * T * S) =
  S 0 2 * T 2 0 + S 1 2 * T 2 1 + S 2 2 * T 2 2 := by
  simp [P,R,Matrix.trace,Matrix.diag,Matrix.mul_apply,Matrix.vecMul,Matrix.mulVec,dotProduct,Fin.sum_univ_succ] <;> ring
lemma trPSRT (S T : M3 ℝ) : Matrix.trace (P * S * R * T) =
  S 1 2 * T 2 1 + S 2 2 * T 2 2 := by
  simp [P,R,Matrix.trace,Matrix.diag,Matrix.mul_apply,Matrix.vecMul,Matrix.mulVec,dotProduct,Fin.sum_univ_succ] <;> ring
lemma trPSTR (S T : M3 ℝ) : Matrix.trace (P * S * T * R) =
  S 2 0 * T 0 2 + S 2 1 * T 1 2 + S 2 2 * T 2 2 := by
  simp [P,R,Matrix.trace,Matrix.diag,Matrix.mul_apply,Matrix.vecMul,Matrix.mulVec,dotProduct,Fin.sum_univ_succ] <;> ring
lemma trPTRS (S T : M3 ℝ) : Matrix.trace (P * T * R * S) =
  S 2 1 * T 1 2 + S 2 2 * T 2 2 := by
  simp [P,R,Matrix.trace,Matrix.diag,Matrix.mul_apply,Matrix.vecMul,Matrix.mulVec,dotProduct,Fin.sum_univ_succ] <;> ring
lemma trPTSR (S T : M3 ℝ) : Matrix.trace (P * T * S * R) =
  S 0 2 * T 2 0 + S 1 2 * T 2 1 + S 2 2 * T 2 2 := by
  simp [P,R,Matrix.trace,Matrix.diag,Matrix.mul_apply,Matrix.vecMul,Matrix.mulVec,dotProduct,Fin.sum_univ_succ] <;> ring
lemma trRPST (S T : M3 ℝ) : Matrix.trace (R * P * S * T) =
  S 2 0 * T 0 2 + S 2 1 * T 1 2 + S 2 2 * T 2 2 := by
  simp [P,R,Matrix.trace,Matrix.diag,Matrix.mul_apply,Matrix.vecMul,Matrix.mulVec,dotProduct,Fin.sum_univ_succ] <;> ring
lemma trRPTS (S T : M3 ℝ) : Matrix.trace (R * P * T * S) =
  S 0 2 * T 2 0 + S 1 2 * T 2 1 + S 2 2 * T 2 2 := by
  simp [P,R,Matrix.trace,Matrix.diag,Matrix.mul_apply,Matrix.vecMul,Matrix.mulVec,dotProduct,Fin.sum_univ_succ] <;> ring
lemma trRSPT (S T : M3 ℝ) : Matrix.trace (R * S * P * T) =
  S 2 1 * T 1 2 + S 2 2 * T 2 2 := by
  simp [P,R,Matrix.trace,Matrix.diag,Matrix.mul_apply,Matrix.vecMul,Matrix.mulVec,dotProduct,Fin.sum_univ_succ] <;> ring
lemma trRSTP (S T : M3 ℝ) : Matrix.trace (R * S * T * P) =
  S 2 0 * T 0 2 + S 2 1 * T 1 2 + S 2 2 * T 2 2 := by
  simp [P,R,Matrix.trace,Matrix.diag,Matrix.mul_apply,Matrix.vecMul,Matrix.mulVec,dotProduct,Fin.sum_univ_succ] <;> ring
lemma trRTPS (S T : M3 ℝ) : Matrix.trace (R * T * P * S) =
  S 1 2 * T 2 1 + S 2 2 * T 2 2 := by
  simp [P,R,Matrix.trace,Matrix.diag,Matrix.mul_apply,Matrix.vecMul,Matrix.mulVec,dotProduct,Fin.sum_univ_succ] <;> ring
lemma trRTSP (S T : M3 ℝ) : Matrix.trace (R * T * S * P) =
  S 0 2 * T 2 0 + S 1 2 * T 2 1 + S 2 2 * T 2 2 := by
  simp [P,R,Matrix.trace,Matrix.diag,Matrix.mul_apply,Matrix.vecMul,Matrix.mulVec,dotProduct,Fin.sum_univ_succ] <;> ring
lemma trSPRT (S T : M3 ℝ) : Matrix.trace (S * P * R * T) =
  S 0 2 * T 2 0 + S 1 2 * T 2 1 + S 2 2 * T 2 2 := by
  simp [P,R,Matrix.trace,Matrix.diag,Matrix.mul_apply,Matrix.vecMul,Matrix.mulVec,dotProduct,Fin.sum_univ_succ] <;> ring
lemma trSPTR (S T : M3 ℝ) : Matrix.trace (S * P * T * R) =
  S 2 1 * T 1 2 + S 2 2 * T 2 2 := by
  simp [P,R,Matrix.trace,Matrix.diag,Matrix.mul_apply,Matrix.vecMul,Matrix.mulVec,dotProduct,Fin.sum_univ_succ] <;> ring
lemma trSRPT (S T : M3 ℝ) : Matrix.trace (S * R * P * T) =
  S 0 2 * T 2 0 + S 1 2 * T 2 1 + S 2 2 * T 2 2 := by
  simp [P,R,Matrix.trace,Matrix.diag,Matrix.mul_apply,Matrix.vecMul,Matrix.mulVec,dotProduct,Fin.sum_univ_succ] <;> ring
lemma trSRTP (S T : M3 ℝ) : Matrix.trace (S * R * T * P) =
  S 1 2 * T 2 1 + S 2 2 * T 2 2 := by
  simp [P,R,Matrix.trace,Matrix.diag,Matrix.mul_apply,Matrix.vecMul,Matrix.mulVec,dotProduct,Fin.sum_univ_succ] <;> ring
lemma trSTPR (S T : M3 ℝ) : Matrix.trace (S * T * P * R) =
  S 2 0 * T 0 2 + S 2 1 * T 1 2 + S 2 2 * T 2 2 := by
  simp [P,R,Matrix.trace,Matrix.diag,Matrix.mul_apply,Matrix.vecMul,Matrix.mulVec,dotProduct,Fin.sum_univ_succ] <;> ring
lemma trSTRP (S T : M3 ℝ) : Matrix.trace (S * T * R * P) =
  S 2 0 * T 0 2 + S 2 1 * T 1 2 + S 2 2 * T 2 2 := by
  simp [P,R,Matrix.trace,Matrix.diag,Matrix.mul_apply,Matrix.vecMul,Matrix.mulVec,dotProduct,Fin.sum_univ_succ] <;> ring
lemma trTPRS (S T : M3 ℝ) : Matrix.trace (T * P * R * S) =
  S 2 0 * T 0 2 + S 2 1 * T 1 2 + S 2 2 * T 2 2 := by
  simp [P,R,Matrix.trace,Matrix.diag,Matrix.mul_apply,Matrix.vecMul,Matrix.mulVec,dotProduct,Fin.sum_univ_succ] <;> ring
lemma trTPSR (S T : M3 ℝ) : Matrix.trace (T * P * S * R) =
  S 1 2 * T 2 1 + S 2 2 * T 2 2 := by
  simp [P,R,Matrix.trace,Matrix.diag,Matrix.mul_apply,Matrix.vecMul,Matrix.mulVec,dotProduct,Fin.sum_univ_succ] <;> ring
lemma trTRPS (S T : M3 ℝ) : Matrix.trace (T * R * P * S) =
  S 2 0 * T 0 2 + S 2 1 * T 1 2 + S 2 2 * T 2 2 := by
  simp [P,R,Matrix.trace,Matrix.diag,Matrix.mul_apply,Matrix.vecMul,Matrix.mulVec,dotProduct,Fin.sum_univ_succ] <;> ring
lemma trTRSP (S T : M3 ℝ) : Matrix.trace (T * R * S * P) =
  S 2 1 * T 1 2 + S 2 2 * T 2 2 := by
  simp [P,R,Matrix.trace,Matrix.diag,Matrix.mul_apply,Matrix.vecMul,Matrix.mulVec,dotProduct,Fin.sum_univ_succ] <;> ring
lemma trTSPR (S T : M3 ℝ) : Matrix.trace (T * S * P * R) =
  S 0 2 * T 2 0 + S 1 2 * T 2 1 + S 2 2 * T 2 2 := by
  simp [P,R,Matrix.trace,Matrix.diag,Matrix.mul_apply,Matrix.vecMul,Matrix.mulVec,dotProduct,Fin.sum_univ_succ] <;> ring
lemma trTSRP (S T : M3 ℝ) : Matrix.trace (T * S * R * P) =
  S 0 2 * T 2 0 + S 1 2 * T 2 1 + S 2 2 * T 2 2 := by
  simp [P,R,Matrix.trace,Matrix.diag,Matrix.mul_apply,Matrix.vecMul,Matrix.mulVec,dotProduct,Fin.sum_univ_succ] <;> ring
lemma scalar5 (M : M3 ℝ) : Matrix.trace ((5 : M3 ℝ) * M) = (5:ℝ) * Matrix.trace M := by
  have h : (5 : M3 ℝ) * M = (5 : ℕ) • M := (nsmul_eq_mul _ _).symm
  rw [h, Matrix.trace_smul, nsmul_eq_mul]
  all_goals norm_num
lemma scalar15 (M : M3 ℝ) : Matrix.trace ((15 : M3 ℝ) * M) = (15:ℝ) * Matrix.trace M := by
  have h : (15 : M3 ℝ) * M = (15 : ℕ) • M := (nsmul_eq_mul _ _).symm
  rw [h, Matrix.trace_smul, nsmul_eq_mul]
  all_goals norm_num
lemma scalar35 (M : M3 ℝ) : Matrix.trace ((35 : M3 ℝ) * M) = (35:ℝ) * Matrix.trace M := by
  have h : (35 : M3 ℝ) * M = (35 : ℕ) • M := (nsmul_eq_mul _ _).symm
  rw [h, Matrix.trace_smul, nsmul_eq_mul]
  all_goals norm_num
lemma scalar4200 (M : M3 ℝ) : Matrix.trace ((4200 : M3 ℝ) * M) = (4200:ℝ) * Matrix.trace M := by
  have h : (4200 : M3 ℝ) * M = (4200 : ℕ) • M := (nsmul_eq_mul _ _).symm
  rw [h, Matrix.trace_smul, nsmul_eq_mul]
  all_goals norm_num
end
end BMV55.Threshold
