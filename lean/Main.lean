import PositiveTransfer
import Comparison

namespace BMV55.Fiber
open scoped ComplexOrder

lemma diag_nonneg {B : M3 ℂ} (hB : B.PosSemidef) (i : Fin 3) : 0 ≤ B i i := by
  have h := hB.2 (Pi.single i 1)
  simpa only [Matrix.mulVec_single_one, ← Pi.single_star, star_one, single_dotProduct,
    one_mul, Matrix.transpose_apply] using h

lemma herm_det (p q s : ℝ) (u v w : ℂ) :
    (herm p q s u v w).det =
      ((delta p q s (Complex.normSq u) (Complex.normSq v) (Complex.normSq w) (tri u v w):ℝ):ℂ) := by
  unfold herm
  rw [det_cyclic3, Complex.mul_conj, Complex.mul_conj, Complex.mul_conj, tri_cast]
  push_cast [delta]
  ring

lemma herm_real_symmetric (p q s i j k : ℝ) : (herm p q s i j k).IsHermitian := by
  ext m n
  fin_cases m <;> fin_cases n <;> simp [Matrix.conjTranspose_apply, herm, cyclic3]

/-- For every positive semidefinite Hermitian input in the simple ordered
eigenbasis of the first PSD factor, the representative has real entries,
is PSD, preserves the whole pencil and increases the alternating trace. -/
theorem psd_fifth_representative (a l r p q s : ℝ) (u v w : ℂ)
    (ha : 0 ≤ a) (hl : 0 < l) (hr : 0 < r) (hB : (herm p q s u v w).PosSemidef) :
    let D := diag3 (a:ℂ) ((a+l:ℝ):ℂ) ((a+l+r:ℝ):ℂ)
    ∃ i j k : ℝ, (herm p q s i j k).PosSemidef ∧
      (∀ x y z : ℝ, ((z:ℂ) • (1 : M3 ℂ) - (-x:ℂ) • D - (-y:ℂ) • herm p q s i j k).det =
        ((z:ℂ) • (1 : M3 ℂ) - (-x:ℂ) • D - (-y:ℂ) • herm p q s u v w).det) ∧
      (Matrix.trace ((D * herm p q s u v w)^5)).re ≤
        (Matrix.trace ((D * herm p q s i j k)^5)).re := by
  dsimp only
  have hp : 0 ≤ p := Complex.zero_le_real.mp (diag_nonneg hB 0)
  have hq : 0 ≤ q := Complex.zero_le_real.mp (diag_nonneg hB 1)
  have hs : 0 ≤ s := Complex.zero_le_real.mp (diag_nonneg hB 2)
  have hd : 0 ≤ (herm p q s u v w).det := by
    rw [hB.1.det_eq_prod_eigenvalues]
    exact Finset.prod_nonneg fun i _ => Complex.zero_le_real.mpr (hB.eigenvalues_nonneg i)
  rw [herm_det] at hd
  obtain ⟨i,j,k,hpen,hf⟩ := fifth_real_representative a l r p q s u v w ha hl hr hp hq hs
    (Complex.zero_le_real.mp hd)
  refine ⟨i,j,k,psd_complex_transfer hB (herm_real_symmetric ..) ?_,hpen,hf⟩
  intro t
  simpa using hpen 0 1 t

end BMV55.Fiber
