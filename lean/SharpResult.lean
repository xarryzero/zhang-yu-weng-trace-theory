import Chamber
import Normalized
import ChamberPSD

namespace BMV55.Chamber

/-- The normalized sharp inequality for the matrix with spectrum (1,2,3). -/
theorem normalized_diameter (s x y : ℝ) (hs : 0 ≤ s) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (4299809774490 / 181561972207 : ℝ)*(x+y)^5 ≤
      Matrix.trace (wordSum (A s x y) ((1/121:ℝ) • B) 5 5)/252 -
      Matrix.trace (((A s x y)*((1/121:ℝ) • B))^5) :=
  (Normalization.normalized_iff _ _ _).mp (sharp_diameter s x y hs hx hy)

theorem normalized_attainment (x : ℝ) :
    Matrix.trace (wordSum (A 0 x 0) ((1/121:ℝ) • B) 5 5)/252 -
      Matrix.trace (((A 0 x 0)*((1/121:ℝ) • B))^5) =
      (4299809774490 / 181561972207 : ℝ)*x^5 :=
  Normalization.normalized_eq _ _ _ (diameter_attained x)

theorem sharp_constant_maximal (c : ℝ)
    (h : ∀ s x y : ℝ, 0 ≤ s → 0 ≤ x → 0 ≤ y →
      c*(x+y)^5 ≤ Matrix.trace (wordSum (A s x y) ((1/121:ℝ) • B) 5 5)/252 -
      Matrix.trace (((A s x y)*((1/121:ℝ) • B))^5)) :
    c ≤ 4299809774490 / 181561972207 := by
  have hc := h 0 1 0 (by norm_num) (by norm_num) (by norm_num)
  rw [normalized_attainment] at hc
  simpa using hc

#print axioms normalized_diameter
#print axioms normalized_attainment
#print axioms sharp_constant_maximal
end BMV55.Chamber
