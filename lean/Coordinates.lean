import Witness

namespace BMV55
section
variable {R : Type*} [CommRing R]

/-- Sum of the three principal two-by-two minors. -/
def e2 (M : M3 R) : R :=
  M 0 0*M 1 1 - M 0 1*M 1 0 +
  (M 0 0*M 2 2 - M 0 2*M 2 0) +
  (M 1 1*M 2 2 - M 1 2*M 2 1)

/-- Independent reverse off-diagonal entries allow a direct specialization
to symmetric matrices or to complex Hermitian matrices. -/
def cyclic3 (b₁ b₂ b₃ x y z X Y Z : R) : M3 R := !![b₁,z,Y; Z,b₂,x; y,X,b₃]

def diag3 (a₁ a₂ a₃ : R) : M3 R := !![a₁,0,0; 0,a₂,0; 0,0,a₃]

theorem det_cyclic3 (b₁ b₂ b₃ x y z X Y Z : R) :
    (cyclic3 b₁ b₂ b₃ x y z X Y Z).det =
      b₁*b₂*b₃-b₁*(x*X)-b₂*(y*Y)-b₃*(z*Z)+(x*y*z+X*Y*Z) := by
  simp [Matrix.det_fin_three, cyclic3]
  ring

theorem det_pencil_cyclic3 (a₁ a₂ a₃ b₁ b₂ b₃ x y z X Y Z t s u : R) :
    (u • (1 : M3 R) - t • diag3 a₁ a₂ a₃ - s • cyclic3 b₁ b₂ b₃ x y z X Y Z).det =
    (u-t*a₁-s*b₁)*(u-t*a₂-s*b₂)*(u-t*a₃-s*b₃)
    - s^2*((u-t*a₁-s*b₁)*(x*X)+(u-t*a₂-s*b₂)*(y*Y)+(u-t*a₃-s*b₃)*(z*Z))
    - s^3*(x*y*z+X*Y*Z) := by
  simp [Matrix.det_fin_three, Matrix.one_apply, cyclic3, diag3]
  ring

theorem mixed_trace (a₁ a₂ a₃ b₁ b₂ b₃ x y z X Y Z : R) :
    Matrix.trace (diag3 a₁ a₂ a₃ * cyclic3 b₁ b₂ b₃ x y z X Y Z) =
      a₁*b₁+a₂*b₂+a₃*b₃ := by
  simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_succ, diag3, cyclic3]
  ring

theorem mixed_e2 (a₁ a₂ a₃ b₁ b₂ b₃ x y z X Y Z : R) :
    e2 (diag3 a₁ a₂ a₃ * cyclic3 b₁ b₂ b₃ x y z X Y Z) =
      a₂*a₃*(b₂*b₃-x*X)+a₁*a₃*(b₁*b₃-y*Y)+a₁*a₂*(b₁*b₂-z*Z) := by
  simp [e2, Matrix.mul_apply, Fin.sum_univ_succ, diag3, cyclic3]
  ring

theorem mixed_det (a₁ a₂ a₃ b₁ b₂ b₃ x y z X Y Z : R) :
    (diag3 a₁ a₂ a₃ * cyclic3 b₁ b₂ b₃ x y z X Y Z).det =
      a₁*a₂*a₃*(b₁*b₂*b₃-b₁*(x*X)-b₂*(y*Y)-b₃*(z*Z)+(x*y*z+X*Y*Z)) := by
  rw [Matrix.det_mul, det_cyclic3]
  simp [Matrix.det_fin_three, diag3]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem trace_fifth_matrix (M : M3 R) :
    Matrix.trace (M^5) =
      (Matrix.trace M)^5 - 5*(Matrix.trace M)^3*e2 M +
      5*Matrix.trace M*(e2 M)^2 + 5*(Matrix.trace M)^2*M.det - 5*e2 M*M.det := by
  simp [pow_succ, Matrix.trace, Matrix.diag, e2, Matrix.det_fin_three,
    Matrix.mul_apply, Fin.sum_univ_succ]
  ring

end
end BMV55
