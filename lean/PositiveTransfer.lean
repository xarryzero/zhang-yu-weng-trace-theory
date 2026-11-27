import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Data.Complex.Order

namespace BMV55

/-- A real symmetric matrix is PSD iff all its strictly positive scalar shifts
have nonzero determinant. The reverse implication uses a negative eigenvalue. -/
theorem psd_of_nonsingular_shifts {n : Type*} [Fintype n] [DecidableEq n]
    {C : Matrix n n ℝ} (hC : C.IsHermitian)
    (hn : ∀ t : ℝ, 0 < t → (t • (1 : Matrix n n ℝ) + C).det ≠ 0) :
    C.PosSemidef := by
  apply hC.posSemidef_of_eigenvalues_nonneg
  intro i
  by_contra! neg
  let e := hC.eigenvalues i
  have hu := (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.mpr (hn (-e) (neg_pos.mpr neg)))
  have hnot := spectrum.mem_iff.mp (hC.eigenvalues_mem_spectrum_real i)
  apply hnot
  rw [Algebra.algebraMap_eq_smul_one]
  have eq : e • (1 : Matrix n n ℝ) - C = -((-e) • (1 : Matrix n n ℝ) + C) := by
    simp [sub_eq_add_neg, add_comm]
  rw [show hC.eigenvalues i = e by rfl, eq]
  exact hu.neg

open scoped ComplexOrder in
theorem psd_shift_nonzero {n : Type*} [Fintype n] [DecidableEq n]
    {B : Matrix n n ℂ} (hB : B.PosSemidef) (t : ℝ) (ht : 0 < t) :
    (((t : ℂ) • (1 : Matrix n n ℂ)) + B).det ≠ 0 := by
  have eq : (t : ℂ) • (1 : Matrix n n ℂ) = Matrix.diagonal (fun _ : n => (t : ℂ)) := by
    ext i j
    by_cases h : i = j <;> simp [Matrix.one_apply, Matrix.diagonal_apply, h]
  rw [eq]
  have hD : (Matrix.diagonal (fun _ : n => (t : ℂ))).PosDef :=
    Matrix.PosDef.diagonal fun _ => Complex.zero_lt_real.mpr ht
  exact (hD.add_posSemidef hB).det_pos.ne'

open scoped ComplexOrder in
theorem psd_transfer {n : Type*} [Fintype n] [DecidableEq n]
    {B : Matrix n n ℂ} {C : Matrix n n ℝ} (hB : B.PosSemidef) (hC : C.IsHermitian)
    (heq : ∀ t : ℝ, (((t : ℂ) • (1 : Matrix n n ℂ))+B).det =
      ((t • (1 : Matrix n n ℝ)+C).det : ℂ)) : C.PosSemidef := by
  refine psd_of_nonsingular_shifts hC (fun t ht hz => ?_)
  exact psd_shift_nonzero hB t ht (by rw [heq, hz]; rfl)

open scoped ComplexOrder in
theorem psd_complex_transfer {n : Type*} [Fintype n] [DecidableEq n]
    {B C : Matrix n n ℂ} (hB : B.PosSemidef) (hC : C.IsHermitian)
    (heq : ∀ t : ℝ, (((t : ℂ) • (1 : Matrix n n ℂ))+C).det =
      (((t : ℂ) • (1 : Matrix n n ℂ))+B).det) : C.PosSemidef := by
  apply hC.posSemidef_of_eigenvalues_nonneg
  intro i
  by_contra! neg
  let e := hC.eigenvalues i
  have hu := (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.mpr
    ((show ((((-e : ℝ):ℂ) • (1 : Matrix n n ℂ))+C).det ≠ 0 by rw [heq]; exact psd_shift_nonzero hB (-e) (neg_pos.mpr neg))))
  have hnot := spectrum.mem_iff.mp (hC.eigenvalues_mem_spectrum_real i)
  apply hnot
  have he : algebraMap ℝ (Matrix n n ℂ) e = (e : ℂ) • (1 : Matrix n n ℂ) := by
    ext i j
    by_cases h : i=j <;> simp [Matrix.algebraMap_matrix_apply, Matrix.one_apply, h]
  rw [show hC.eigenvalues i = e by rfl, he]
  have eq : (e : ℂ) • (1 : Matrix n n ℂ) - C =
      -((((-e : ℝ) : ℂ)) • (1 : Matrix n n ℂ) + C) := by simp [sub_eq_add_neg, add_comm]
  rw [eq]
  exact hu.neg

end BMV55




