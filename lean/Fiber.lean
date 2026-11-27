import BMV55
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp

namespace BMV55.Fiber

def pencil (a b c p q s U V W T x y z : ℝ) : ℝ :=
  (z+x*a+y*p)*(z+x*b+y*q)*(z+x*c+y*s) -
  y^2*((z+x*a+y*p)*U+(z+x*b+y*q)*V+(z+x*c+y*s)*W) + y^3*T

def second (a b c p q s U V W : ℝ) : ℝ :=
  b*c*(q*s-U)+a*c*(p*s-V)+a*b*(p*q-W)

theorem real_edges {U V W T : ℝ} (hU : 0 ≤ U) (hV : 0 ≤ V) (hW : 0 ≤ W)
    (he : T^2 = 4*U*V*W) :
    ∃ i j k : ℝ, i^2 = U ∧ j^2 = V ∧ k^2 = W ∧ 2*i*j*k = T := by
  have h : (2 * Real.sqrt U * Real.sqrt V * Real.sqrt W)^2 = T^2 := by
    rw [he]
    simp only [mul_pow, Real.sq_sqrt hU, Real.sq_sqrt hV, Real.sq_sqrt hW]
    ring
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with hp | hn
  · exact ⟨_,_,_,Real.sq_sqrt hU, Real.sq_sqrt hV, Real.sq_sqrt hW,hp⟩
  · refine ⟨-Real.sqrt U,Real.sqrt V,Real.sqrt W,?_,Real.sq_sqrt hV,Real.sq_sqrt hW,?_⟩
    · simpa using Real.sq_sqrt hU
    · linarith

/-- A real representative of the same entire spectral pencil has no larger
second product invariant. U,V,W encode the squared edges 23,31,12. -/
theorem endpoint (a l r p q s U V W T : ℝ)
    (hl : 0 < l) (hr : 0 < r) (hU : 0 ≤ U) (hV : 0 ≤ V) (hW : 0 ≤ W)
    (hphase : T^2 ≤ 4*U*V*W) :
    ∃ i j k : ℝ,
      (∀ x y z : ℝ,
        pencil a (a+l) (a+l+r) p q s (i^2) (j^2) (k^2) (2*i*j*k) x y z =
        pencil a (a+l) (a+l+r) p q s U V W T x y z) ∧
      second a (a+l) (a+l+r) p q s (i^2) (j^2) (k^2) ≤
        second a (a+l) (a+l+r) p q s U V W := by
  let τ := V / (l+r)
  let f := fun t : ℝ => 4*(U+r*t)*(V-(l+r)*t)*(W+l*t) -
    (T+(p*r-q*(l+r)+s*l)*t)^2
  have hlr : 0 < l+r := by positivity
  have hτ : 0 ≤ τ := div_nonneg hV hlr.le
  have hz : V-(l+r)*τ = 0 := by dsimp [τ]; field_simp
  have h0 : 0 ≤ f 0 := by simpa [f] using sub_nonneg.mpr hphase
  have h1 : f τ ≤ 0 := by dsimp [f]; rw [hz]; nlinarith [sq_nonneg (T+(p*r-q*(l+r)+s*l)*τ)]
  have hf : Continuous f := by dsimp [f]; fun_prop
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc' hτ hf.continuousOn
      (show (0:ℝ) ∈ Set.Icc (f τ) (f 0) from ⟨h1,h0⟩)
  have htV : 0 ≤ V-(l+r)*t := by
    have := mul_le_mul_of_nonneg_left ht.2 hlr.le
    linarith
  have ht0 := ht.1
  have htU : 0 ≤ U+r*t := by positivity
  have htW : 0 ≤ W+l*t := by positivity
  have hsq : (T+(p*r-q*(l+r)+s*l)*t)^2 =
      4*(U+r*t)*(V-(l+r)*t)*(W+l*t) := by
    exact (sub_eq_zero.mp he).symm
  obtain ⟨i,j,k,hi,hj,hk,hT⟩ := real_edges htU htV htW hsq
  refine ⟨i,j,k,?_,?_⟩
  · intro x y z
    rw [hi,hj,hk,hT]
    unfold pencil
    ring
  · rw [hi,hj,hk]
    unfold second
    have hh : 0 ≤ l*r*(l+r)*t := by positivity
    linarith only [hh]

end BMV55.Fiber
