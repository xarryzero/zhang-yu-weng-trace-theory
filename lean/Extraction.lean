import Moments
import Mathlib.Tactic.Module
namespace BMV55
private theorem axL (A B : M3 ℂ) (n : Nat) :
    wordSum A B (n+1) 0 = A * wordSum A B n 0 := by
  cases n <;> simp [wordSum,pow_succ']
private theorem axR (A B : M3 ℂ) (n : Nat) :
    wordSum A B 0 (n+1) = B * wordSum A B 0 n := by
  simp [wordSum,pow_succ']
private theorem inner (A B : M3 ℂ) (n m : Nat) :
    wordSum A B (n+1) (m+1) = A * wordSum A B n (m+1) + B * wordSum A B (n+1) m := by
  rw [wordSum]

private theorem expand1 (A B : M3 ℂ) (t : ℂ) :
    (A+t • B)^1 = t^0 • wordSum A B 1 0 + t^1 • wordSum A B 0 1 := by simp [wordSum]

private theorem expand2 (A B : M3 ℂ) (t : ℂ) :
    (A+t • B)^2 = t^0 • wordSum A B 2 0 + t^1 • wordSum A B 1 1 + t^2 • wordSum A B 0 2 := by
  rw [show (A+t • B)^2 = (A+t • B)*(A+t • B)^1 from pow_succ' _ 1, expand1]
  simp only [axL A B 1, axR A B 1, inner A B 0 0, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_add]
  module

private theorem expand3 (A B : M3 ℂ) (t : ℂ) :
    (A+t • B)^3 = t^0 • wordSum A B 3 0 + t^1 • wordSum A B 2 1 + t^2 • wordSum A B 1 2 + t^3 • wordSum A B 0 3 := by
  rw [show (A+t • B)^3 = (A+t • B)*(A+t • B)^2 from pow_succ' _ 2, expand2]
  simp only [axL A B 2, axR A B 2, inner A B 1 0, inner A B 0 1, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_add]
  module

private theorem expand4 (A B : M3 ℂ) (t : ℂ) :
    (A+t • B)^4 = t^0 • wordSum A B 4 0 + t^1 • wordSum A B 3 1 + t^2 • wordSum A B 2 2 + t^3 • wordSum A B 1 3 + t^4 • wordSum A B 0 4 := by
  rw [show (A+t • B)^4 = (A+t • B)*(A+t • B)^3 from pow_succ' _ 3, expand3]
  simp only [axL A B 3, axR A B 3, inner A B 2 0, inner A B 1 1, inner A B 0 2, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_add]
  module

private theorem expand5 (A B : M3 ℂ) (t : ℂ) :
    (A+t • B)^5 = t^0 • wordSum A B 5 0 + t^1 • wordSum A B 4 1 + t^2 • wordSum A B 3 2 + t^3 • wordSum A B 2 3 + t^4 • wordSum A B 1 4 + t^5 • wordSum A B 0 5 := by
  rw [show (A+t • B)^5 = (A+t • B)*(A+t • B)^4 from pow_succ' _ 4, expand4]
  simp only [axL A B 4, axR A B 4, inner A B 3 0, inner A B 2 1, inner A B 1 2, inner A B 0 3, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_add]
  module

private theorem expand6 (A B : M3 ℂ) (t : ℂ) :
    (A+t • B)^6 = t^0 • wordSum A B 6 0 + t^1 • wordSum A B 5 1 + t^2 • wordSum A B 4 2 + t^3 • wordSum A B 3 3 + t^4 • wordSum A B 2 4 + t^5 • wordSum A B 1 5 + t^6 • wordSum A B 0 6 := by
  rw [show (A+t • B)^6 = (A+t • B)*(A+t • B)^5 from pow_succ' _ 5, expand5]
  simp only [axL A B 5, axR A B 5, inner A B 4 0, inner A B 3 1, inner A B 2 2, inner A B 1 3, inner A B 0 4, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_add]
  module

private theorem expand7 (A B : M3 ℂ) (t : ℂ) :
    (A+t • B)^7 = t^0 • wordSum A B 7 0 + t^1 • wordSum A B 6 1 + t^2 • wordSum A B 5 2 + t^3 • wordSum A B 4 3 + t^4 • wordSum A B 3 4 + t^5 • wordSum A B 2 5 + t^6 • wordSum A B 1 6 + t^7 • wordSum A B 0 7 := by
  rw [show (A+t • B)^7 = (A+t • B)*(A+t • B)^6 from pow_succ' _ 6, expand6]
  simp only [axL A B 6, axR A B 6, inner A B 5 0, inner A B 4 1, inner A B 3 2, inner A B 2 3, inner A B 1 4, inner A B 0 5, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_add]
  module

private theorem expand8 (A B : M3 ℂ) (t : ℂ) :
    (A+t • B)^8 = t^0 • wordSum A B 8 0 + t^1 • wordSum A B 7 1 + t^2 • wordSum A B 6 2 + t^3 • wordSum A B 5 3 + t^4 • wordSum A B 4 4 + t^5 • wordSum A B 3 5 + t^6 • wordSum A B 2 6 + t^7 • wordSum A B 1 7 + t^8 • wordSum A B 0 8 := by
  rw [show (A+t • B)^8 = (A+t • B)*(A+t • B)^7 from pow_succ' _ 7, expand7]
  simp only [axL A B 7, axR A B 7, inner A B 6 0, inner A B 5 1, inner A B 4 2, inner A B 3 3, inner A B 2 4, inner A B 1 5, inner A B 0 6, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_add]
  module

private theorem expand9 (A B : M3 ℂ) (t : ℂ) :
    (A+t • B)^9 = t^0 • wordSum A B 9 0 + t^1 • wordSum A B 8 1 + t^2 • wordSum A B 7 2 + t^3 • wordSum A B 6 3 + t^4 • wordSum A B 5 4 + t^5 • wordSum A B 4 5 + t^6 • wordSum A B 3 6 + t^7 • wordSum A B 2 7 + t^8 • wordSum A B 1 8 + t^9 • wordSum A B 0 9 := by
  rw [show (A+t • B)^9 = (A+t • B)*(A+t • B)^8 from pow_succ' _ 8, expand8]
  simp only [axL A B 8, axR A B 8, inner A B 7 0, inner A B 6 1, inner A B 5 2, inner A B 4 3, inner A B 3 4, inner A B 2 5, inner A B 1 6, inner A B 0 7, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_add]
  module

private theorem expand10 (A B : M3 ℂ) (t : ℂ) :
    (A+t • B)^10 = t^0 • wordSum A B 10 0 + t^1 • wordSum A B 9 1 + t^2 • wordSum A B 8 2 + t^3 • wordSum A B 7 3 + t^4 • wordSum A B 6 4 + t^5 • wordSum A B 5 5 + t^6 • wordSum A B 4 6 + t^7 • wordSum A B 3 7 + t^8 • wordSum A B 2 8 + t^9 • wordSum A B 1 9 + t^10 • wordSum A B 0 10 := by
  rw [show (A+t • B)^10 = (A+t • B)*(A+t • B)^9 from pow_succ' _ 9, expand9]
  simp only [axL A B 9, axR A B 9, inner A B 8 0, inner A B 7 1, inner A B 6 2, inner A B 5 3, inner A B 4 4, inner A B 3 5, inner A B 2 6, inner A B 1 7, inner A B 0 8, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_add]
  module

/-- A finite polarization certificate extracts the central (5,5) coefficient.
Its ten samples correspond to the positive and negative integers 1 through 5. -/
theorem equal_balanced_words (A B C : M3 ℂ)
    (h : ∀ t u : ℝ, ((u:ℂ) • (1 : M3 ℂ) + (A+(t:ℂ) • B)).det =
      ((u:ℂ) • (1 : M3 ℂ) + (A+(t:ℂ) • C)).det) :
    Matrix.trace (wordSum A B 5 5) = Matrix.trace (wordSum A C 5 5) := by
  have eqn (t : ℝ) := shifted_trace_power (h t) 10
  simp only [expand10, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul] at eqn
  have ep1 := eqn 1
  have em1 := eqn (-1)
  have ep2 := eqn 2
  have em2 := eqn (-2)
  have ep3 := eqn 3
  have em3 := eqn (-3)
  have ep4 := eqn 4
  have em4 := eqn (-4)
  have ep5 := eqn 5
  have em5 := eqn (-5)
  norm_num at ep1 em1 ep2 em2 ep3 em3 ep4 em4 ep5 em5
  linear_combination (323/5760)*(ep1-em1) + (-13/240)*(ep2-em2) + (29/1280)*(ep3-em3) + (-19/4320)*(ep4-em4) + (13/34560)*(ep5-em5)
end BMV55
