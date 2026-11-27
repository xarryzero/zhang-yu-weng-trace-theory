import Fiber
import Coordinates
import Mathlib.Data.Complex.Basic

open ComplexConjugate
namespace BMV55.Fiber

noncomputable def herm (p q s : ℝ) (x y z : ℂ) : M3 ℂ :=
  cyclic3 (p:ℂ) (q:ℂ) (s:ℂ) x y z (conj x) (conj y) (conj z)

def delta (p q s U V W T : ℝ) := p*q*s-p*U-q*V-s*W+T
def tri (x y z : ℂ) : ℝ := 2*(x*y*z).re

theorem phase_le (x y z : ℂ) :
    (tri x y z)^2 ≤ 4*Complex.normSq x*Complex.normSq y*Complex.normSq z := by
  have h := Complex.normSq_apply (x*y*z)
  simp only [map_mul] at h
  unfold tri
  nlinarith [sq_nonneg (x*y*z).im]

theorem tri_cast (x y z : ℂ) :
    x*y*z+conj x*conj y*conj z = ((tri x y z : ℝ):ℂ) := by
  rw [← map_mul, ← map_mul]
  apply Complex.ext <;> simp [tri] <;> ring

theorem eval_pencil (a b c p q s : ℝ) (u v w : ℂ) (x y z : ℝ) :
    (((z:ℂ) • (1 : M3 ℂ) - (-x:ℂ) • diag3 (a:ℂ) (b:ℂ) (c:ℂ)
      - (-y:ℂ) • herm p q s u v w).det) =
    ((pencil a b c p q s (Complex.normSq u) (Complex.normSq v) (Complex.normSq w)
      (tri u v w) x y z : ℝ):ℂ) := by
  unfold herm
  rw [det_pencil_cyclic3, Complex.mul_conj, Complex.mul_conj, Complex.mul_conj, tri_cast]
  push_cast [pencil]
  ring

theorem eval_fifth (a b c p q s : ℝ) (u v w : ℂ) :
    (Matrix.trace ((diag3 (a:ℂ) (b:ℂ) (c:ℂ) * herm p q s u v w)^5)).re =
    power5 (a*p+b*q+c*s)
      (second a b c p q s (Complex.normSq u) (Complex.normSq v) (Complex.normSq w))
      (a*b*c*delta p q s (Complex.normSq u) (Complex.normSq v) (Complex.normSq w) (tri u v w)) := by
  unfold herm
  rw [trace_fifth_matrix, mixed_trace, mixed_e2, mixed_det, Complex.mul_conj,
      Complex.mul_conj, Complex.mul_conj, tri_cast]
  have h : ∀ v : ℝ, (v:ℂ).re = v := fun _ => rfl
  rw [← h (power5 ..)]
  congr 1
  push_cast [power5, second, delta]
  ring

@[simp] theorem tri_real (i j k : ℝ) : tri (i:ℂ) (j:ℂ) (k:ℂ) = 2*i*j*k := by
  simp [tri]
  ring

theorem pencil_at_zero (a b c p q s U V W T : ℝ) :
    pencil a b c p q s U V W T 0 1 0 = delta p q s U V W T := by
  unfold pencil delta
  ring

/-- In the ordered eigenbasis of A, arbitrary complex off-diagonal phases
can be replaced by real entries while matching the complete determinant
pencil and increasing the fifth alternating trace. -/
theorem fifth_real_representative (a l r p q s : ℝ) (u v w : ℂ)
    (ha : 0 ≤ a) (hl : 0 < l) (hr : 0 < r)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hs : 0 ≤ s)
    (hd : 0 ≤ delta p q s (Complex.normSq u) (Complex.normSq v) (Complex.normSq w) (tri u v w)) :
    ∃ i j k : ℝ,
       (∀ x y z : ℝ, ((z:ℂ) • (1 : M3 ℂ) - (-x:ℂ) • diag3 (a:ℂ) ((a+l:ℝ):ℂ) ((a+l+r:ℝ):ℂ)
        - (-y:ℂ) • herm p q s i j k).det =
        ((z:ℂ) • (1 : M3 ℂ) - (-x:ℂ) • diag3 (a:ℂ) ((a+l:ℝ):ℂ) ((a+l+r:ℝ):ℂ)
        - (-y:ℂ) • herm p q s u v w).det) ∧
       (Matrix.trace ((diag3 (a:ℂ) ((a+l:ℝ):ℂ) ((a+l+r:ℝ):ℂ) * herm p q s u v w)^5)).re ≤
       (Matrix.trace ((diag3 (a:ℂ) ((a+l:ℝ):ℂ) ((a+l+r:ℝ):ℂ) * herm p q s i j k)^5)).re := by
  obtain ⟨i,j,k,hpencil,he⟩ := endpoint a l r p q s _ _ _ _ hl hr
    (Complex.normSq_nonneg u) (Complex.normSq_nonneg v) (Complex.normSq_nonneg w) (phase_le u v w)
  have hn (t : ℝ) : Complex.normSq (t:ℂ) = t^2 := by simp [Complex.normSq_apply, pow_two]
  refine ⟨i,j,k,?_,?_⟩
  · intro x y z
    rw [eval_pencil,eval_pencil]
    simpa only [hn, tri_real] using congrArg Complex.ofReal (hpencil x y z)
  · rw [eval_fifth,eval_fifth,hn,hn,hn,tri_real]
    have hh := hpencil 0 1 0
    rw [pencil_at_zero,pencil_at_zero] at hh
    rw [hh]
    apply power5_antitone _ _ _ _ (by positivity) (by positivity) he
    have nu := Complex.normSq_nonneg u
    have nv := Complex.normSq_nonneg v
    have nw := Complex.normSq_nonneg w
    have h1 : 0 ≤ (a+l)*(a+l+r)*Complex.normSq u := by positivity
    have h2 : 0 ≤ a*(a+l+r)*Complex.normSq v := by positivity
    have h3 : 0 ≤ a*(a+l)*Complex.normSq w := by positivity
    have h4 := second_invariant_bound (a*p) ((a+l)*q) ((a+l+r)*s)
    unfold second
    linarith only [h1,h2,h3,h4]

end BMV55.Fiber
