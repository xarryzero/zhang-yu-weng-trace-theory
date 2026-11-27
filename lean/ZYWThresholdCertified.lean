import ZYWThresholdSuffices
import ZYWWordsCertificate
namespace BMV55.Threshold
open BMV55.Mixed BMV55.ZYWAlgebra
noncomputable section
theorem coefficientwise_iff_from_archive
    (hi : ∀ (i : Fin 26) (v : Nat → ℝ), ev 7 v (defect i) = ev 7 v (Archive55.certificate i))
    (t : ℝ) : (∀ k, 0 ≤ gapCoeff t k) ↔ t=0 ∨ 2≤t^2 := by
  constructor
  · exact nonnegative_coefficients_only_if t
  · rintro (rfl|ht)
    · intro k; rw [zero_all_coefficients]
    · apply coefficientwise_of_positive_classes t (fun h => by subst t; norm_num at ht)
      intro i
      have he : reify 7 (coords (t^2-2)) (defect i) = reify 7 (coords (t^2-2)) (Archive55.certificate i) := by
        apply MvPolynomial.funext
        intro g
        rw [eval_reify,eval_reify,hi]
      rw [he]
      exact good_reify _ _ _ (good_coords _ (sub_nonneg.mpr ht)) (Archive55.certPos i)
#print axioms coefficientwise_iff_from_archive
end
end BMV55.Threshold
