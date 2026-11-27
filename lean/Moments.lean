import Main
import Words
namespace BMV55
section
variable {R : Type*} [CommRing R]

theorem det_shift (M : M3 R) (t : R) :
    (t • (1 : M3 R) + M).det =
      t^3+t^2*Matrix.trace M+t*e2 M+M.det := by
  simp [Matrix.det_fin_three, Matrix.one_apply, Matrix.trace, Matrix.diag, Fin.sum_univ_succ,e2]
  ring

theorem cubic_matrix (M : M3 R) :
    M^3 = Matrix.trace M • M^2 - e2 M • M + M.det • 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pow_succ, Matrix.trace, Matrix.diag, e2, Matrix.det_fin_three, Matrix.one_apply,
      Fin.sum_univ_succ, Matrix.mul_apply] <;> ring

theorem cubic_trace (M : M3 R) (n : Nat) :
    Matrix.trace (M^(n+3)) = Matrix.trace M*Matrix.trace (M^(n+2)) -
    e2 M * Matrix.trace (M^(n+1)) + M.det * Matrix.trace (M^n) := by
  rw [pow_add M n 3, cubic_matrix, Matrix.mul_add, Matrix.mul_sub]
  simp [←pow_add, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, pow_succ M n]

theorem square_trace (M : M3 R) :
    Matrix.trace (M^2) = (Matrix.trace M)^2-2*e2 M := by
  simp [pow_two, Matrix.trace, Matrix.diag, e2, Matrix.mul_apply, Fin.sum_univ_succ]
  ring

theorem trace_power_congr {M N : M3 R}
    (h1 : Matrix.trace M = Matrix.trace N) (h2 : e2 M=e2 N) (h3 : M.det=N.det) :
    ∀ n : Nat, Matrix.trace (M^n)=Matrix.trace (N^n)
  | 0 => by simp
  | 1 => by simpa using h1
  | 2 => by rw [square_trace, square_trace, h1, h2]
  | n+3 => by
    rw [cubic_trace,cubic_trace,h1,h2,h3,trace_power_congr h1 h2 h3 n,
      trace_power_congr h1 h2 h3 (n+1),trace_power_congr h1 h2 h3 (n+2)]

end

theorem shifted_trace_power {M N : M3 ℂ}
    (hd : ∀ u : ℝ, ((u:ℂ) • (1:M3 ℂ)+M).det = ((u:ℂ) • (1:M3 ℂ)+N).det)
    (n : Nat) : Matrix.trace (M^n) = Matrix.trace (N^n) := by
  have h0 := hd 0
  have h1 := hd 1
  have hm := hd (-1)
  simp only [det_shift] at h0 h1 hm
  norm_num at h0 h1 hm
  apply trace_power_congr _ _ h0
  · linear_combination (h1+hm)/2 - h0
  · linear_combination (h1-hm)/2

end BMV55

