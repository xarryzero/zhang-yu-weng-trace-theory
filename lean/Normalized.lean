import Words
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace BMV55.Normalization
lemma scale_words (A B : M3 ℝ) (r : ℝ) : ∀ n m,
    wordSum A (r • B) n m = r^m • wordSum A B n m
  | 0,m => by simp [wordSum, smul_pow]
  | n+1,0 => by simp [wordSum]
  | n+1,m+1 => by
    rw [wordSum, wordSum, scale_words A B r n (m+1), scale_words A B r (n+1) m]
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_add]
    rw [pow_succ]
    ring_nf

lemma scale_gap (A B : M3 ℝ) (r : ℝ) :
    Matrix.trace (wordSum A (r • B) 5 5) - 252 * Matrix.trace ((A*(r • B))^5) =
    r^5 * (Matrix.trace (wordSum A B 5 5) - 252 * Matrix.trace ((A*B)^5)) := by
  rw [scale_words, Matrix.mul_smul, smul_pow, Matrix.trace_smul, Matrix.trace_smul]
  change _ * _ - 252 * (_ * _) = _ * (_ - 252 * _)
  ring

theorem normalized_iff (A B : M3 ℝ) (q : ℝ) :
    154793151881640*q ≤ Matrix.trace (wordSum A B 5 5) - 252 * Matrix.trace ((A*B)^5) ↔
    (4299809774490 / 181561972207 : ℝ)*q ≤
      Matrix.trace (wordSum A ((1/121:ℝ) • B) 5 5)/252 -
      Matrix.trace ((A*((1/121:ℝ) • B))^5) := by
  have h := scale_gap A B (1/121:ℝ)
  rw [show (1/121:ℝ)^5=1/25937424601 by norm_num] at h
  constructor <;> intro h' <;> linarith only [h,h']

theorem normalized_eq (A B : M3 ℝ) (q : ℝ)
    (he : Matrix.trace (wordSum A B 5 5) - 252*Matrix.trace ((A*B)^5)=154793151881640*q) :
    Matrix.trace (wordSum A ((1/121:ℝ) • B) 5 5)/252 -
      Matrix.trace ((A*((1/121:ℝ) • B))^5) = (4299809774490/181561972207:ℝ)*q := by
  have h := scale_gap A B (1/121:ℝ)
  rw [show (1/121:ℝ)^5=1/25937424601 by norm_num,he] at h
  linarith only [h]

#print axioms BMV55.Normalization.normalized_iff
#print axioms BMV55.Normalization.normalized_eq
end BMV55.Normalization

