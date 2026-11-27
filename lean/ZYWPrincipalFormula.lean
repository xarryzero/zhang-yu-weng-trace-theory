import ZYWPrincipalAngles
import Mathlib.Tactic.FieldSimp
namespace BMV55.PrincipalAngles
open ZYWAlgebra
set_option linter.unnecessarySeqFocus false
noncomputable def angleNumerator (u : ℝ) : Bool → Bool → ℝ
| false,false => u^2
| true,true => (u+2)^2
| _,_ => u^2+4*u+8

theorem numer_exact (u : ℝ) (j k : Bool) :
  ev 1 (fun _=>u) (numer j k) = angleNumerator u j k := by
  cases j <;> cases k <;> simp [ev,horner,numer,angleNumerator] <;> ring

theorem principal_angle_formula (i : Fin 26) (j k : Bool) {u : ℝ} (hu : 0 ≤ u) :
  let lambdaVal := angleNumerator u j k / (u+4)^2
  ev 1 (fun _ => u) (column i j k) / (u+4)^10 = lambdaVal^(runs i) - lambdaVal^5 := by
  dsimp only
  rw [pure_column,numer_exact]
  let d := (u+4)^2
  have h0 : d ≠ 0 := by dsimp [d]; positivity
  have hm : ∀ z : Fin 26, runs z ≤ 5 := by decide +kernel
  have hd : (u+4)^10 = d^5 := by dsimp [d]; ring
  rw [hd, pow_mul]
  change (_ * d^(5-runs i) - _)/d^5 = _ - _
  rw [sub_div,div_pow,div_pow]
  congr 1
  apply (div_eq_div_iff (pow_ne_zero _ h0) (pow_ne_zero _ h0)).mpr
  rw [mul_assoc,← pow_add,Nat.sub_add_cancel (hm i)]

#print axioms principal_angle_formula
end BMV55.PrincipalAngles

