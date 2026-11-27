import ZYWAlgebraLift
import ZYWWordsStrict
namespace BMV55.Trilogy
open ZYWAlgebra ReflectionFrame Necklace
/-- Sign and equality for a physical word once the exact integer table has been identified. -/
theorem from_expansion
    (hidentity : ∀ i v, ev 7 v (defect i) = ev 7 v (Archive55.certificate i))
    (t a x y b p q : ℝ) (ht : 2 ≤ t^2)
    (ha : 0≤a) (hx : 0≤x) (hy : 0≤y) (hb : 0≤b) (hp : 0≤p) (hq : 0≤q)
    (w : List Bool) (hw : balanced w) :
    ((D a x y * B t b p q)^5).trace ≤ (eval (D a x y) (B t b p q) w).trace ∧
    ((eval (D a x y) (B t b p q) w).trace = ((D a x y * B t b p q)^5).trace ↔
      alternatingClass w ∨ Commute (D a x y) (B t b p q)) := by
  let v := vals (t^2-2) a x y b p q
  have hv : ∀ j, 0 ≤ v j := allVals_nonnegative (sub_nonneg.mpr ht) ha hx hy hb hp hq
  apply matrix_sign_lift _ _ _ _ _ _ _ ht _ _ w hw
  · intro i
    rw [hidentity]
    exact ev_nonneg 7 v _ hv (Archive55.certPos i)
  · intro hcom i hi
    rw [hidentity]
    apply Archive55.cert_strict i hi v hv
    apply lt_of_le_of_ne (witness_nonneg hx hy hp hq)
    intro he
    exact hcom ((witness_zero_iff_commute ht hx hy hp hq).mp he.symm)

end BMV55.Trilogy
