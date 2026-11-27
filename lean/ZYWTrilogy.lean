import ZYWDiameter
import ZYWWordsSpectrum
import ZYWAlternationTheorem
import ZYWThresholdFinal
import ZYWThresholdBoundary
import ZYWRealization
import ZYWGridReplay
import ZYWGridUniqueness
import ZYWPrincipalFormula
import ZYWWordsCoverage

/-! Entry point for the three named results and their boundary statements.

* BMV55.Chamber.normalized_diameter and normalized_equality_iff give the sharp normalized
  five-power inequality with the complete equality locus.
* BMV55.Trilogy.alternation and strict_alternation give the statement for every balanced
  physical matrix word, including the reflection boundary and degenerate spectra.
* BMV55.Fiber.realization takes an arbitrary Hermitian PSD input in an ordered simple
  eigenbasis of the first factor and produces a real symmetric PSD witness.
-/

#print axioms BMV55.Chamber.normalized_diameter
#print axioms BMV55.Chamber.normalized_equality_iff
#print axioms BMV55.Chamber.sharp_constant_maximal
#print axioms BMV55.Trilogy.alternation
#print axioms BMV55.Trilogy.strict_alternation
#print axioms BMV55.Threshold.reflection_threshold
#print axioms BMV55.Threshold.all_coefficients_nonnegative_iff
#print axioms BMV55.Fiber.realization
#print axioms BMV55.Trilogy.exact_grid_replay
#print axioms ZYW.Interpolation.grid_unisolvent
