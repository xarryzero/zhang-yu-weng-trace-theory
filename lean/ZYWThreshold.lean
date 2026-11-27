import Witness
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.MonoidAlgebra.Defs
namespace BMV55.Threshold
noncomputable section
def denom (t : ℝ) := t^2+2
def value (t : ℝ) := 800*t^4*(t^2-2)/(3*(denom t)^4)
theorem denom_pos (t : ℝ) : 0 < denom t := by unfold denom; positivity
theorem value_nonneg_iff (t : ℝ) : 0 ≤ value t ↔ t = 0 ∨ 2 ≤ t^2 := by
  unfold value
  have hd : 0 < 3 * denom t ^ 4 := by have := denom_pos t; positivity
  rw [le_div_iff₀ hd, zero_mul]
  constructor
  · intro h
    by_cases e : t = 0
    · exact Or.inl e
    · right
      have hp : 0 < 800*t^4 := by positivity
      exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_left hp).mp h)
  · rintro (rfl | h)
    · norm_num
    · exact mul_nonneg (by positivity) (sub_nonneg.mpr h)
theorem value_neg_iff (t : ℝ) : value t < 0 ↔ t ≠ 0 ∧ t^2 < 2 := by
  rw [← not_le, value_nonneg_iff, not_or, not_le]
theorem value_zero_iff (t : ℝ) : value t = 0 ↔ t = 0 ∨ t^2 = 2 := by
  unfold value
  have h := denom_pos t
  rw [div_eq_zero_iff]
  simp [ne_of_gt h, sub_eq_zero]
theorem value_pos_iff (t : ℝ) : 0 < value t ↔ 2 < t^2 := by
  constructor
  · intro h
    rcases (value_nonneg_iff t).mp h.le with e | e
    · subst t; norm_num [value] at h
    · exact lt_of_le_of_ne e (fun he => h.ne' ((value_zero_iff _).mpr (.inr he.symm)))
  · intro h
    have hn : t ≠ 0 := fun e => by subst t; norm_num at h
    exact lt_of_le_of_ne ((value_nonneg_iff _).mpr (.inr h.le))
      (fun e => ((value_zero_iff _).mp e.symm).elim hn h.ne')
/-- The kth and lth columns of the Householder matrix correspond to the
two nested positive-increment projections of the ordered spectrum. -/
def q (t : ℝ) : M3 ℝ := (denom t)⁻¹ •
  !![2-t^2, -2*t, -2*t; -2*t,t^2,-2; -2*t,-2,t^2]
def P : M3 ℝ := !![0,0,0; 0,1,0; 0,0,1]
def R : M3 ℝ := !![0,0,0; 0,0,0; 0,0,1]
def S (t : ℝ) : M3 ℝ := q t * P * (q t).transpose
def T (t : ℝ) : M3 ℝ := q t * R * (q t).transpose

/-- A sparse matrix formula for the polarized Frobenius commutator. -/
theorem reflection_entry_formula (t : ℝ) :
    (200/3 : ℝ) * S t 0 2 * T t 0 2 = value t := by
  have h := (denom_pos t).ne'
  simp [S,T,P,R,q,Matrix.mul_apply,Matrix.transpose_apply,Fin.sum_univ_succ,
    Matrix.smul_apply,smul_eq_mul,value]
  field_simp [h]
  dsimp [denom]
  ring
end
end BMV55.Threshold

