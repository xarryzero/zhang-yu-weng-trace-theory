import ZYWThresholdResult
import Mathlib.Data.Real.Sqrt
namespace BMV55.Threshold
/-- At the two nonzero boundary parameters the mixed coefficient vanishes.
Its zero at the isolated commuting parameter is included separately. -/
theorem exact_critical_parameters (t : ℝ) :
 mixedCoeff P R (S t) (T t) = 0 ↔ t = 0 ∨ t = -Real.sqrt 2 ∨ t = Real.sqrt 2 := by
  rw [reflection_threshold,value_zero_iff]
  have h : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
  constructor
  · rintro (h0|hs)
    · exact Or.inl h0
    · have hf : (t+Real.sqrt 2)*(t-Real.sqrt 2)=0 := by nlinarith only [h,hs]
      rcases mul_eq_zero.mp hf with hf|hf
      · right; left; linarith
      · right; right; linarith
  · rintro (rfl|rfl|rfl)
    · exact Or.inl rfl
    · right; simp
    · exact Or.inr h
theorem signed_threshold_even (t : ℝ) : value (-t) = value t := by unfold value denom; ring
#print axioms exact_critical_parameters
end BMV55.Threshold

