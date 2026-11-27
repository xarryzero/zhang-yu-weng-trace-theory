import ZYWIdentity
import ZYWAlternationLift
namespace BMV55.Trilogy
open ZYWAlgebra ReflectionFrame Necklace
/-- Zhang–Yu–Weng Alternation Theorem. The ordered spectra are parametrized by
their three nonnegative gaps independently. Equality includes both zero and
repeated eigenvalues and the threshold t²=2. -/
theorem alternation (t a x y b p q : ℝ) (ht : 2 ≤ t^2)
    (ha : 0≤a) (hx : 0≤x) (hy : 0≤y) (hb : 0≤b) (hp : 0≤p) (hq : 0≤q)
    (w : List Bool) (hw : balanced w) :
    ((D a x y * B t b p q)^5).trace ≤ (eval (D a x y) (B t b p q) w).trace ∧
    ((eval (D a x y) (B t b p q) w).trace = ((D a x y * B t b p q)^5).trace ↔
      alternatingClass w ∨ Commute (D a x y) (B t b p q)) :=
  from_expansion PackedMatrix.archive_identity t a x y b p q ht ha hx hy hb hp hq w hw

theorem strict_alternation (t a x y b p q : ℝ) (ht : 2 ≤ t^2)
    (ha : 0≤a) (hx : 0≤x) (hy : 0≤y) (hb : 0≤b) (hp : 0≤p) (hq : 0≤q)
    (w : List Bool) (hw : balanced w) (hn : ¬alternatingClass w) :
    ((D a x y * B t b p q)^5).trace < (eval (D a x y) (B t b p q) w).trace ↔
      ¬ Commute (D a x y) (B t b p q) := by
  have h := alternation t a x y b p q ht ha hx hy hb hp hq w hw
  constructor
  · intro hlt hc
    exact hlt.ne' (h.2.mpr (Or.inr hc))
  · intro hnc
    apply lt_of_le_of_ne h.1
    intro he
    exact (h.2.mp he.symm).elim hn hnc

#print axioms alternation
#print axioms strict_alternation
end BMV55.Trilogy
