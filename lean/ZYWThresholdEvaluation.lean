import ZYWThresholdResult
import ZYWWordsFrame
namespace BMV55.Threshold
noncomputable section
open BMV55.Mixed
set_option linter.unnecessarySeqFocus false
/-- The scalar monomial with the six spectral-gap exponents. -/
def monValue (g : Fin 6 → ℝ) (d : E) : ℝ :=
  g 0^d.1 * g 1^d.2.1 * g 2^d.2.2.1 * g 3^d.2.2.2.1 * g 4^d.2.2.2.2.1 * g 5^d.2.2.2.2.2
def scalarMonoid (g : Fin 6 → ℝ) : Multiplicative E →* ℝ where
  toFun k := monValue g k.toAdd
  map_one' := by simp [monValue]
  map_mul' x y := by simp [monValue,pow_add]; ring
def evaluate (g : Fin 6 → ℝ) : Algebra6 (M3 ℝ) →+* M3 ℝ :=
  AddMonoidAlgebra.liftNCRingHom (RingHom.id _)
    ((algebraMap ℝ (M3 ℝ)).toMonoidHom.comp (scalarMonoid g))
    (fun x k => (Algebra.commutes (monValue g k.toAdd) x).symm)
theorem evaluate_mono (g : Fin 6 → ℝ) (k : E) (M : M3 ℝ) :
  evaluate g (mono k M) = monValue g k • M := by
  change AddMonoidAlgebra.liftNC _ _ (AddMonoidAlgebra.single k M) = _
  rw [AddMonoidAlgebra.liftNC_single]
  change M * algebraMap ℝ (M3 ℝ) (monValue g k) = _
  rw [← Algebra.commutes (monValue g k) M, ← Algebra.smul_def]
lemma gap_decomposition (s x y : ℝ) : s • (1 : M3 ℝ) + x • P + y • R =
    ReflectionFrame.D s x y := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [P,R,ReflectionFrame.D,Matrix.one_apply,smul_eq_mul]
theorem evaluate_a (g : Fin 6 → ℝ) : evaluate g (aa P R) = ReflectionFrame.D (g 0) (g 1) (g 2) := by
  simpa [aa,evaluate_mono,monValue] using gap_decomposition (g 0) (g 1) (g 2)
theorem evaluate_b (t : ℝ) (g : Fin 6 → ℝ) :
  evaluate g (bb (S t) (T t)) = ReflectionFrame.B t (g 3) (g 4) (g 5) := by
  have h : q t = ReflectionFrame.Q t := rfl
  have hQt : ReflectionFrame.Q t * (ReflectionFrame.Q t).transpose = 1 := by
    rw [ReflectionFrame.Q_symmetric]
    simpa only [ReflectionFrame.Q_symmetric] using ReflectionFrame.Q_orthogonal t
  simp only [bb,map_add,evaluate_mono]
  simp [monValue]
  rw [ReflectionFrame.B, ← gap_decomposition]
  simp only [Matrix.mul_add,add_mul,Matrix.mul_smul,Matrix.smul_mul,mul_one,hQt,S,T,h]
/-- Evaluation of the polynomial word sum and alternating product returns
the unreduced matrices in the physical Householder model. -/
theorem evaluate_model (g : Fin 6 → ℝ) (t : ℝ) :
 let A := ReflectionFrame.D (g 0) (g 1) (g 2)
 let B := ReflectionFrame.B t (g 3) (g 4) (g 5)
 evaluate g (wordSum (aa P R) (bb (S t) (T t)) 5 5) = wordSum A B 5 5 ∧
 evaluate g ((aa P R * bb (S t) (T t))^5) = (A*B)^5 := by
  simp [map_wordSum,evaluate_a,evaluate_b]
def gapCoeff (t : ℝ) (k : E) :=
  Matrix.trace ((wordSum (aa P R) (bb (S t) (T t)) 5 5) k)/252 -
    Matrix.trace (((aa P R * bb (S t) (T t))^5) k)
theorem nonnegative_coefficients_only_if (t : ℝ) (h : ∀ k, 0 ≤ gapCoeff t k) :
  t = 0 ∨ 2 ≤ t^2 :=
  (coefficient_nonnegative_iff t).1 (h (3,1,1,3,1,1))
#print axioms reflection_threshold
#print axioms evaluate_model
#print axioms nonnegative_coefficients_only_if
end
end BMV55.Threshold

