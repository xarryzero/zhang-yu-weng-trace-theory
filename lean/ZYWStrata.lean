import ZYWWordsFrame
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
namespace BMV55.ReflectionFrame
set_option maxHeartbeats 2500000
set_option linter.unnecessarySeqFocus false

/-- Precisely the commuting strata at and above the reflection threshold.
    x,y and v,w are the two upper spectral gaps of A and B. -/
def commutingStrata (u x y v w : ℝ) : Prop :=
  (x=0 ∧ y=0) ∨ (v=0 ∧ w=0) ∨ (u=0 ∧ y=0 ∧ w=0)

/-- A common positive witness in every nonalternating numerator. -/
noncomputable def witness (u x y v w : ℝ) : ℝ :=
  u^8*x^5*v^5 + x^5*w^5 + y^5*v^5 + y^5*w^5

theorem witness_nonneg {u x y v w : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hv : 0 ≤ v) (hw : 0 ≤ w) :
    0 ≤ witness u x y v w := by unfold witness; positivity

theorem witness_zero_iff {u x y v w : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hv : 0 ≤ v) (hw : 0 ≤ w) :
    witness u x y v w = 0 ↔ commutingStrata u x y v w := by
  unfold commutingStrata witness
  constructor
  · intro h
    have ha : 0 ≤ u^8*x^5*v^5 := by positivity
    have hb : 0 ≤ x^5*w^5 := by positivity
    have hc : 0 ≤ y^5*v^5 := by positivity
    have hd : 0 ≤ y^5*w^5 := by positivity
    have e1 : u^8*x^5*v^5 = 0 := by linarith only [h,hb,hc,hd,ha]
    have e2 : x^5*w^5 = 0 := by linarith only [h,hb,hc,hd,ha]
    have e3 : y^5*v^5 = 0 := by linarith only [h,hb,hc,hd,ha]
    have e4 : y^5*w^5 = 0 := by linarith only [h,hb,hc,hd,ha]
    simp only [mul_eq_zero, pow_eq_zero_iff (by decide : (5:ℕ) ≠ 0), pow_eq_zero_iff (by decide : (8:ℕ) ≠ 0)] at e1 e2 e3 e4
    clear ha hb hc hd hx hy hv hw h
    tauto
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl,rfl⟩) <;> simp

private theorem commutator_02 (t a x y b v w : ℝ) :
    (t^2+2)^2*((D a x y * B t b v w) 0 2 - (B t b v w * D a x y) 0 2)
      = 2*t*(x+y)*((t^2-2)*v+t^2*w) := by
  have h := (denominator_pos t).ne'
  simp only [B, Q_symmetric] 
  simp [D,Q,F,Matrix.mul_apply,Fin.sum_univ_succ,Matrix.transpose_apply,smul_eq_mul]
  field_simp
  <;> ring

private theorem commutator_12 (t a x y b v w : ℝ) :
    (t^2+2)^2*((D a x y * B t b v w) 1 2 - (B t b v w * D a x y) 1 2)
      = 2*t^2*y*(2*v+w) := by
  have h := (denominator_pos t).ne'
  simp only [B, Q_symmetric] 
  simp [D,Q,F,Matrix.mul_apply,Fin.sum_univ_succ,Matrix.transpose_apply,smul_eq_mul]
  field_simp
  <;> ring

private theorem commuting_of_strata {t a x y b v w : ℝ}
    (H : commutingStrata (t^2-2) x y v w) : Commute (D a x y) (B t b v w) := by
  rcases H with (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨hu,rfl,rfl⟩)
  · show _ * _ = _ * _
    have hD : D a 0 0 = a • (1:M3 ℝ) := by ext i j; fin_cases i <;> fin_cases j <;> simp [D,Matrix.one_apply,smul_eq_mul]
    rw [hD, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one]
  · show _ * _ = _ * _
    have hD : D b 0 0 = b • (1:M3 ℝ) := by ext i j; fin_cases i <;> fin_cases j <;> simp [D,Matrix.one_apply,smul_eq_mul]
    have hQ : Q t * (Q t).transpose = 1 := by simpa only [Q_symmetric] using Q_orthogonal t
    unfold B
    rw [hD,Matrix.mul_smul,mul_one,Matrix.smul_mul,hQ,Matrix.smul_mul,Matrix.mul_smul,one_mul,mul_one]
  · have ht : t^2=2 := sub_eq_zero.mp hu
    show _ * _ = _ * _
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [B, Q_symmetric] <;>
      simp [D,Q,F,Matrix.mul_apply,Fin.sum_univ_succ,Matrix.transpose_apply,smul_eq_mul,ht] <;> ring

theorem commute_iff_strata {t a x y b v w : ℝ} (ht : 2 ≤ t^2)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hv : 0 ≤ v) (hw : 0 ≤ w) :
    Commute (D a x y) (B t b v w) ↔ commutingStrata (t^2-2) x y v w := by
  refine ⟨?_,commuting_of_strata⟩
  intro H
  have he : D a x y * B t b v w = B t b v w * D a x y := H.eq
  have h02 := commutator_02 t a x y b v w
  have h12 := commutator_12 t a x y b v w
  rw [he, sub_self, mul_zero] at h02 h12
  have ht0 : t ≠ 0 := by rintro rfl; norm_num at ht
  have ht2 : 0 < t^2 := lt_of_lt_of_le (by norm_num) ht
  have hu : 0 ≤ t^2-2 := by linarith
  by_cases hxy : x+y=0
  · exact Or.inl ⟨by linarith, by linarith⟩
  have hz : (t^2-2)*v+t^2*w = 0 :=
    (mul_eq_zero.mp h02.symm).resolve_left (mul_ne_zero (mul_ne_zero (by norm_num) ht0) hxy)
  have hb : 0 ≤ (t^2-2)*v := mul_nonneg hu hv
  have hw' : 0 ≤ t^2*w := mul_nonneg ht2.le hw
  have h1 : (t^2-2)*v = 0 := by linarith
  have h2 : t^2*w = 0 := by linarith
  have hw0 : w=0 := (mul_eq_zero.mp h2).resolve_left ht2.ne'
  by_cases hv0 : v=0
  · exact Or.inr (Or.inl ⟨hv0,hw0⟩)
  have hu0 := (mul_eq_zero.mp h1).resolve_right hv0
  have hvp : 0 < 2*v+w := by have := lt_of_le_of_ne hv (Ne.symm hv0); linarith
  have h3 := (mul_eq_zero.mp h12.symm).resolve_right hvp.ne'
  have hy0 := (mul_eq_zero.mp h3).resolve_left (mul_ne_zero (by norm_num) ht2.ne')
  exact Or.inr (Or.inr ⟨hu0,hy0,hw0⟩)

theorem witness_zero_iff_commute {t a x y b v w : ℝ} (ht : 2 ≤ t^2)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hv : 0 ≤ v) (hw : 0 ≤ w) :
    witness (t^2-2) x y v w = 0 ↔ Commute (D a x y) (B t b v w) :=
  (witness_zero_iff hx hy hv hw).trans (commute_iff_strata ht hx hy hv hw).symm
#print axioms witness_zero_iff_commute
end BMV55.ReflectionFrame
