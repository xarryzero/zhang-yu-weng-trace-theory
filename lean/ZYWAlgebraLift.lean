import ZYWAlgebraSemantics
import ZYWStrata
import ZYWWordsLift
namespace BMV55.ZYWAlgebra
open Necklace ReflectionFrame
set_option linter.unnecessarySeqFocus false

theorem physical_defect (t a x y b p q : ℝ) (ht : t ≠ 0) (i : Fin 26) :
    ev 7 (vals (t^2-2) a x y b p q) (defect i) =
       (t^2+2)^10 * (((representative i).map (fun e =>
       (D a x y)^e * B t b p q)).prod.trace - ((D a x y * B t b p q)^5).trace) := by
  have hc : ∀ j : Fin 26, (expand (representative j)).count false = 5 := by decide +kernel
  have ha : alternating.count false = 5 := by decide
  have he : eval (D a x y) (B t b p q) alternating = (D a x y * B t b p q)^5 := eval_alternating _ _
  simp only [defect,plus,times,ev_add,ev_scale,physical_trace t a x y b p q ht,
    hc,ha,he,eval_expand]
  norm_num
  <;> ring

theorem allVals_nonnegative {u a x y b p q : ℝ} (hu : 0≤u) (ha : 0≤a) (hx : 0≤x) (hy : 0≤y)
    (hb : 0≤b) (hp : 0≤p) (hq : 0≤q) : ∀ j, 0 ≤ vals u a x y b p q j := by
  intro j
  rcases j with _ | j
  · exact hu
  rcases j with _ | j
  · exact ha
  rcases j with _ | j
  · exact hx
  rcases j with _ | j
  · exact hy
  rcases j with _ | j
  · exact hb
  rcases j with _ | j
  · exact hp
  rcases j with _ | j
  · exact hq
  exact le_rfl

/-- The matrix-level lifting step from representative sign tests. -/
theorem matrix_sign_lift (t a x y b p q : ℝ) (ht : 2≤t^2)
    (hs : ∀ i, 0 ≤ ev 7 (vals (t^2-2) a x y b p q) (defect i))
    (hss : ¬ Commute (D a x y) (B t b p q) →
      ∀ i, i ≠ 25 → 0 < ev 7 (vals (t^2-2) a x y b p q) (defect i))
    (w : List Bool) (hb : balanced w) :
    ((D a x y * B t b p q)^5).trace ≤ (eval (D a x y) (B t b p q) w).trace ∧
    ((eval (D a x y) (B t b p q) w).trace = ((D a x y * B t b p q)^5).trace ↔
      alternatingClass w ∨ Commute (D a x y) (B t b p q)) := by
  have ht0 : t ≠ 0 := by rintro rfl; norm_num at ht
  have hd : 0 < (t^2+2)^10 := by positivity
  constructor
  · apply lower_of_representatives _ _ _ w hb
    intro i
    have hi := hs i
    rw [physical_defect _ _ _ _ _ _ _ ht0] at hi
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hi hd)
  · constructor
    · intro he
      by_contra hn
      push_neg at hn
      have hl := strict_of_representatives (D a x y) (B t b p q) (by
        intro i hi
        have h25 : i ≠ 25 := by rintro rfl; exact hi (by decide)
        have hs' := hss hn.2 i h25
        rw [physical_defect _ _ _ _ _ _ _ ht0] at hs'
        exact sub_pos.mp (pos_of_mul_pos_right hs' hd.le)) w hb hn.1
      exact (ne_of_lt hl) he.symm
    · rintro (h|h)
      · exact alternating_equality _ _ _ h
      · rw [commuting_equality _ _ h _ hb]

end BMV55.ZYWAlgebra

