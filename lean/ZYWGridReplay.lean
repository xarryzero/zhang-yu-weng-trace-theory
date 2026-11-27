import ZYWIdentity
import ZYWAlgebraEndpoint
import ZYWIntegerReplay
namespace BMV55.Trilogy
open ZYWAlgebra Necklace ReflectionFrame Archive55

/-- At every point of the independent 126,126-comparison replay, the archived
polynomial equals the directly multiplied, denominator-cleared matrix trace gap. -/
theorem exact_grid_replay (node : GridNode) :
    let i := node.1
    let t : ℝ := node.2.1.val
    let a := node.2.2.1.val
    let b := node.2.2.2.val
    let A := D 1 a.1.val a.2.val
    let B := numeratorB t 1 b.1.val b.2.val
    ev 7 (vals (t^2-2) 1 a.1.val a.2.val 1 b.1.val b.2.val) (certificate i) =
      ((representative i).map (fun e => A ^ e * B)).prod.trace - ((A*B)^5).trace := by
  dsimp only
  rw [← PackedMatrix.archive_identity]
  exact defect_cleared _ _ _ _ _ _ _ _

/-- Exact arithmetic over Z, including the endpoint t=0. Here the word
products and the polynomial evaluation are both integer-valued. -/
theorem integral_grid_replay (node : GridNode) :
    let i := node.1
    let t : Int := node.2.1.val
    let a := node.2.2.1.val
    let b := node.2.2.2.val
    let A := IntegerReplay.Di 1 a.1.val a.2.val
    let B := IntegerReplay.Fi t * IntegerReplay.Di 1 b.1.val b.2.val * (IntegerReplay.Fi t).transpose
    IntegerReplay.intEval 7 (IntegerReplay.ivals (t^2-2) 1 a.1.val a.2.val 1 b.1.val b.2.val) (certificate i) =
      (eval A B (expand (representative i))).trace - ((A*B)^5).trace := by
  exact IntegerReplay.integral_replay_from_expansion PackedMatrix.archive_identity _ _ _ _ _ _ _ _

#print axioms integral_grid_replay
#print axioms exact_grid_replay
end BMV55.Trilogy

