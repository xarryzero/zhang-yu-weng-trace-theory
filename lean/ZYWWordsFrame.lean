import Witness
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

namespace BMV55.ReflectionFrame
set_option linter.unnecessarySeqFocus false

/-- Consecutive gaps of a sorted spectrum, including its least eigenvalue. -/
noncomputable def D (a x y : ℝ) : M3 ℝ := !![a,0,0;0,a+x,0;0,0,a+x+y]

/-- Numerator of the reflection orthogonal to (t,1,1). -/
noncomputable def F (t : ℝ) : M3 ℝ :=
  !![2-t^2,-2*t,-2*t; -2*t,t^2,-2; -2*t,-2,t^2]

noncomputable def Q (t : ℝ) : M3 ℝ := (t^2+2)⁻¹ • F t

noncomputable def B (t b x y : ℝ) : M3 ℝ := Q t * D b x y * (Q t).transpose

theorem denominator_pos (t : ℝ) : 0 < t^2+2 := by positivity

theorem Q_householder (t : ℝ) : Q t = (1 : M3 ℝ) -
    (2 / (t^2 + 2)) • Matrix.vecMulVec ![t,1,1] ![t,1,1] := by
  have h := (denominator_pos t).ne'
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Q,F, Matrix.one_apply, Matrix.vecMulVec, smul_eq_mul] <;> field_simp <;> ring

theorem Q_symmetric (t : ℝ) : (Q t).transpose = Q t := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem Q_orthogonal (t : ℝ) : (Q t).transpose * Q t = 1 := by
  have h := (denominator_pos t).ne'
  rw [Q_symmetric]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Q,F,Matrix.mul_apply,Fin.sum_univ_succ,Matrix.one_apply,smul_eq_mul] <;>
    field_simp <;> ring

theorem D_psd (b x y : ℝ) (hb : 0 ≤ b) (hx : 0 ≤ x) (hy : 0 ≤ y) : RealPSD (D b x y) := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> rfl
  · intro v
    have h : 0 ≤ b*(v 0)^2+(b+x)*(v 1)^2+(b+x+y)*(v 2)^2 := by positivity
    convert h using 1 <;> simp [D, dotProduct, Matrix.mulVec, Fin.sum_univ_succ] <;> ring

theorem B_psd (t b x y : ℝ) (hb : 0 ≤ b) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    RealPSD (B t b x y) := by
  obtain ⟨hs,hp⟩ := D_psd b x y hb hx hy
  constructor
  · simp [B, Matrix.transpose_mul, hs, Matrix.mul_assoc]
  · intro v
    unfold B
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose]
    exact hp _
end BMV55.ReflectionFrame
