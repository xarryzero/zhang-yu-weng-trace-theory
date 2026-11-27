import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Algebraic certificates for the five-by-five refined BMV study. -/
namespace BMV55

/-- Newton power sum at fixed elementary symmetric invariants. -/
def power5 (a b c : ℝ) : ℝ :=
  a^5 - 5*a^3*b + 5*a*b^2 + 5*a^2*c - 5*b*c

theorem newton5 (x y z : ℝ) :
    power5 (x+y+z) (x*y+y*z+z*x) (x*y*z) = x^5+y^5+z^5 := by
  unfold power5
  ring

/-- Exact divided difference with respect to the second symmetric invariant. -/
theorem power5_difference (a u v c : ℝ) :
    power5 a u c - power5 a v c =
      5*(v-u)*(a^3 + c - a*(u+v)) := by
  unfold power5
  ring

theorem second_invariant_bound (x y z : ℝ) :
    3*(x*y+y*z+z*x) ≤ (x+y+z)^2 := by
  nlinarith [sq_nonneg (x-y), sq_nonneg (y-z), sq_nonneg (z-x)]

/-- Both second invariants obey the Newton bound; this gives a uniform slope bound. -/
theorem power5_slope_lower (a u v c : ℝ) (ha : 0 ≤ a) (huv : u ≤ v)
    (hv : 3*v ≤ a^2) :
    5*(v-u)*(a^3/3+c) ≤ power5 a u c - power5 a v c := by
  have hd : 0 ≤ v-u := sub_nonneg.mpr huv
  rw [power5_difference]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h : 0 ≤ a*(2*a^2 - 3*(u+v)) :=
    mul_nonneg ha (by linarith)
  nlinarith

theorem power5_antitone (a u v c : ℝ) (ha : 0 ≤ a) (hc : 0 ≤ c)
    (huv : u ≤ v) (hv : 3*v ≤ a^2) :
    power5 a v c ≤ power5 a u c := by
  have h := power5_slope_lower a u v c ha huv hv
  have hd : 0 ≤ v-u := sub_nonneg.mpr huv
  have : 0 ≤ 5*(v-u)*(a^3/3+c) := by positivity
  linarith

theorem power5_strict (a u v c : ℝ) (ha : 0 < a) (hc : 0 ≤ c)
    (huv : u < v) (hv : 3*v ≤ a^2) :
    power5 a v c < power5 a u c := by
  have h := power5_slope_lower a u v c ha.le huv.le hv
  have hd : 0 < v-u := sub_pos.mpr huv
  have : 0 < 5*(v-u)*(a^3/3+c) := by positivity
  linarith

end BMV55

