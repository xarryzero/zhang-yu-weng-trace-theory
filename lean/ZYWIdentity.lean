import Mathlib.Tactic.FinCases
import ZYWPackedCase00
import ZYWPackedCase01
import ZYWPackedCase02
import ZYWPackedCase03
import ZYWPackedCase04
import ZYWPackedCase05
import ZYWPackedCase06
import ZYWPackedCase07
import ZYWPackedCase08
import ZYWPackedCase09
import ZYWPackedCase10
import ZYWPackedCase11
import ZYWPackedCase12
import ZYWPackedCase13
import ZYWPackedCase14
import ZYWPackedCase15
import ZYWPackedCase16
import ZYWPackedCase17
import ZYWPackedCase18
import ZYWPackedCase19
import ZYWPackedCase20
import ZYWPackedCase21
import ZYWPackedCase22
import ZYWPackedCase23
import ZYWPackedCase24
import ZYWPackedCase25
import ZYWIdentityBridge
namespace BMV55.PackedMatrix
open ZYWAlgebra
/-- The exact archived integer expansion is the original matrix trace polynomial,
for every real evaluation and all 26 cyclic classes. -/
theorem archive_identity (i : Fin 26) (v : Nat → ℝ) :
    ev 7 v (defect i) = ev 7 v (Archive55.certificate i) := by
  apply identity_from_integer_check i _ v
  fin_cases i
  · exact checked00
  · exact checked01
  · exact checked02
  · exact checked03
  · exact checked04
  · exact checked05
  · exact checked06
  · exact checked07
  · exact checked08
  · exact checked09
  · exact checked10
  · exact checked11
  · exact checked12
  · exact checked13
  · exact checked14
  · exact checked15
  · exact checked16
  · exact checked17
  · exact checked18
  · exact checked19
  · exact checked20
  · exact checked21
  · exact checked22
  · exact checked23
  · exact checked24
  · exact checked25
end BMV55.PackedMatrix

