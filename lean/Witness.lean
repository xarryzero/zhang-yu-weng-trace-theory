import BMV55
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Matrix.Notation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

namespace BMV55

abbrev M3 (R : Type*) := Matrix (Fin 3) (Fin 3) R

def A : M3 ℤ := !![0,0,0; 0,16,0; 0,0,25]
def B0 : M3 ℤ := !![5,0,5; 0,5,0; 5,0,5]
def B1 : M3 ℤ := !![5,4,0; 4,5,3; 0,3,5]
noncomputable def realize : M3 ℤ →+* M3 ℝ := (Int.castRingHom ℝ).mapMatrix
@[simp] theorem realize_apply (M : M3 ℤ) (i j : Fin 3) :
    realize M i j = ((M i j : ℤ) : ℝ) := rfl

/-- Symmetry and nonnegativity of the associated real quadratic form. -/
def RealPSD (M : M3 ℝ) : Prop :=
  M.transpose = M ∧ ∀ v : Fin 3 → ℝ, 0 ≤ dotProduct v (M.mulVec v)

theorem witness_psd : RealPSD (realize A) ∧ RealPSD (realize B0) ∧ RealPSD (realize B1) := by
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> rfl
  · intro v
    norm_num [dotProduct,Matrix.mulVec, Fin.sum_univ_succ, A]
    nlinarith [sq_nonneg (v 1), sq_nonneg (v 2)]
  · ext i j
    fin_cases i <;> fin_cases j <;> rfl
  · intro v
    norm_num [dotProduct,Matrix.mulVec, Fin.sum_univ_succ, B0]
    nlinarith [sq_nonneg (v 0+v 2), sq_nonneg (v 1)]
  · ext i j
    fin_cases i <;> fin_cases j <;> rfl
  · intro v
    norm_num [dotProduct,Matrix.mulVec, Fin.sum_univ_succ, B1]
    nlinarith [sq_nonneg (5*v 0+4*v 1), sq_nonneg (5*v 2+3*v 1)]

noncomputable def pencilDet (B : M3 ℤ) (x y z : ℝ) : ℝ :=
  (z • (1 : M3 ℝ) - x • realize A - y • realize B).det

theorem same_pencil (x y z : ℝ) : pencilDet B0 x y z = pencilDet B1 x y z := by
  unfold pencilDet
  simp [Matrix.det_fin_three, Matrix.one_apply, A, B0, B1]
  ring

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem alternating_zero : Matrix.trace ((A*B0)^5) = 33794378125 := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem alternating_one : Matrix.trace ((A*B1)^5) = 128350628125 := by decide

theorem trace_realize (M : M3 ℤ) : Matrix.trace (realize M) = ((Matrix.trace M : ℤ) : ℝ) := by
  simp [Matrix.trace, Matrix.diag, Fin.sum_univ_succ]

theorem alternating_real_difference :
    Matrix.trace ((realize A * realize B1)^5) -
      Matrix.trace ((realize A * realize B0)^5) = 94556250000 := by
  simp only [← map_mul, ← map_pow, trace_realize, alternating_zero, alternating_one]
  norm_num

end BMV55


