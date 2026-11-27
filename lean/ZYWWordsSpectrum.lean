import ChamberPSD
namespace BMV55.ChamberInput

/-- Characteristic determinant of the displayed normalized matrix, for every real argument. -/
theorem normalized_characteristic_determinant (z : ℝ) :
    (z • (1 : M3 ℝ) - (1/121 : ℝ) • B).det = (z-1)*(z-2)*(z-3) := by
  simp [B, Matrix.det_fin_three,Matrix.one_apply,smul_eq_mul, Matrix.cons_val]
  ring

theorem normalized_characteristic_roots (z : ℝ) :
    (z • (1 : M3 ℝ) - (1/121 : ℝ) • B).det = 0 ↔ z=1 ∨ z=2 ∨ z=3 := by
  rw [normalized_characteristic_determinant]
  simp only [mul_eq_zero,sub_eq_zero,or_assoc]

end BMV55.ChamberInput
