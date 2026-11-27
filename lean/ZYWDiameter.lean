import SharpResult
import Mathlib.Tactic.LinearCombination
namespace BMV55.Chamber
/-- Equality includes the entire scalar locus and the nonscalar boundary ray. -/
theorem normalized_equality_iff (s x y : ℝ) (hs : 0 ≤ s) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (Matrix.trace (wordSum (A s x y) ((1/121:ℝ) • B) 5 5)/252 -
      Matrix.trace (((A s x y)*((1/121:ℝ) • B))^5) =
       (4299809774490 / 181561972207 : ℝ)*(x+y)^5) ↔
    y=0 ∧ (s=0 ∨ x=0) := by
  constructor
  · intro he
    have hscale := Normalization.scale_gap (A s x y) B (1/121:ℝ)
    rw [show (1/121:ℝ)^5=1/25937424601 by norm_num, trace_gap] at hscale
    have hz : 684543075289920*s^3*x^2 + 1369300438598400*s^3*x*y + 840866184829440*s^3*y^2 + 1099429030133280*s^2*x^3 + 3366708280689600*s^2*x^2*y + 3956707203894720*s^2*x*y^2 + 1462162986329760*s^2*y^3 + 683104558866840*s*x^4 + 2822521822084800*s*x^3*y + 4902935233299840*s*x^2*y^2 + 3580846352835840*s*x*y^3 + 952200702743400*s*y^4 + 31631335291800*x^4*y + 304175365163280*x^3*y^2 + 468478937628720*x^2*y^3 + 293306952136320*x*y^4 + 67528765089000*y^5 = 0 := by
      linear_combination (-25937424601)*hscale + (252*25937424601)*he
    have hrest : 0 ≤ 1369300438598400*s^3*x*y + 840866184829440*s^3*y^2 + 1099429030133280*s^2*x^3 + 3366708280689600*s^2*x^2*y + 3956707203894720*s^2*x*y^2 + 1462162986329760*s^2*y^3 + 683104558866840*s*x^4 + 2822521822084800*s*x^3*y + 4902935233299840*s*x^2*y^2 + 3580846352835840*s*x*y^3 + 952200702743400*s*y^4 + 31631335291800*x^4*y + 304175365163280*x^3*y^2 + 468478937628720*x^2*y^3 + 293306952136320*x*y^4 := by positivity
    have hfir : 0 ≤ 684543075289920*s^3*x^2 := by positivity
    have hlast : 0 ≤ 67528765089000*y^5 := by positivity
    have h1 : y=0 := by
      by_contra h
      have hy' : 0 < y := lt_of_le_of_ne hy (Ne.symm h)
      have hpos : 0 < 67528765089000*y^5 := by positivity
      linarith only [hz,hrest,hfir,hpos]
    refine ⟨h1, ?_⟩
    by_contra h
    push_neg at h
    have hs' : 0 < s := lt_of_le_of_ne hs (Ne.symm h.1)
    have hx' : 0 < x := lt_of_le_of_ne hx (Ne.symm h.2)
    have hpos : 0 < 684543075289920*s^3*x^2 := by positivity
    linarith only [hz,hrest,hpos,hlast]
  · rintro ⟨rfl, h | h⟩
    · subst s
      simpa using normalized_attainment x
    · subst x
      apply Normalization.normalized_eq
      rw [trace_gap]
      ring

#print axioms normalized_equality_iff
end BMV55.Chamber
