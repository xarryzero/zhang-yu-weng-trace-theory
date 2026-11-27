import ZYWThresholdCertified
import ZYWIdentity
namespace BMV55.Threshold
/-- Zhang–Yu–Weng Reflection Threshold Formula: all six-gap coefficients of
the actual averaged trace defect are nonnegative precisely on the indicated
closed region and the isolated commuting parameter. -/
theorem all_coefficients_nonnegative_iff (t : ℝ) :
 (∀ k, 0 ≤ gapCoeff t k) ↔ t = 0 ∨ 2 ≤ t^2 :=
 coefficientwise_iff_from_archive PackedMatrix.archive_identity t
#print axioms all_coefficients_nonnegative_iff
end BMV55.Threshold
