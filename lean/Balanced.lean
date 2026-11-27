import Extraction

namespace BMV55.Fiber
open scoped ComplexOrder

/-- End-to-end reduction of the dimension-three (5,5) comparison for a
simple first spectrum. The comparator refers to the actual matrix product
and the word coefficient is the raw (unnormalized) sum of 252 words. -/
theorem balanced_real_representative (a l r p q s : ℝ) (u v w : ℂ)
    (ha : 0 ≤ a) (hl : 0 < l) (hr : 0 < r) (hB : (herm p q s u v w).PosSemidef) :
    let D := diag3 (a:ℂ) ((a+l:ℝ):ℂ) ((a+l+r:ℝ):ℂ)
    let B := herm p q s u v w
    ∃ i j k : ℝ, let C := herm p q s i j k
      C.PosSemidef ∧
      (∀ x y z : ℝ, ((z:ℂ) • (1 : M3 ℂ) - (-x:ℂ) • D - (-y:ℂ) • C).det =
        ((z:ℂ) • (1 : M3 ℂ) - (-x:ℂ) • D - (-y:ℂ) • B).det) ∧
      Matrix.trace (wordSum D B 5 5) = Matrix.trace (wordSum D C 5 5) ∧
      (Matrix.trace ((D*B)^5)).re ≤ (Matrix.trace ((D*C)^5)).re := by
  dsimp only
  obtain ⟨i,j,k,hC,hpen,hf⟩ := psd_fifth_representative a l r p q s u v w ha hl hr hB
  refine ⟨i,j,k,hC,hpen,equal_balanced_words _ _ _ ?_,hf⟩
  intro t z
  simpa [sub_eq_add_neg, add_assoc] using (hpen 1 t z).symm

end BMV55.Fiber
