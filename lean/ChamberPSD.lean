import Words
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
namespace BMV55.ChamberInput
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 15000000
set_option maxRecDepth 50000
noncomputable def A (s x y : ℝ) : M3 ℝ := !![s,0,0; 0,s+x,0; 0,0,s+x+y]
noncomputable def B : M3 ℝ := !![229,-30,96; -30,210,54; 96,54,287]
noncomputable def frame : M3 ℝ := !![7,-6,6; 6,9,2; -6,2,9]
noncomputable def sm : M3 ℝ := !![1,0,0;0,2,0;0,0,3]

theorem frame_orthogonal : frame.transpose*frame = (121:ℝ) • (1:M3 ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [frame,Matrix.mul_apply,Matrix.one_apply,Fin.sum_univ_succ]

theorem frame_decomposition : B=frame*sm*frame.transpose := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [frame,sm,B,Matrix.mul_apply,Fin.sum_univ_succ]

theorem chamber_psd (s x y : ℝ) (hs : 0≤s) (hx : 0≤x) (hy : 0≤y) :
    RealPSD (A s x y) ∧ RealPSD B := by
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> rfl
  · intro v
    have h : 0 ≤ s*(v 0)^2+(s+x)*(v 1)^2+(s+x+y)*(v 2)^2 := by positivity
    convert h using 1 <;> simp [A, dotProduct, Matrix.mulVec, Fin.sum_univ_succ] <;> ring
  · ext i j
    fin_cases i <;> fin_cases j <;> rfl
  · intro v
    have h : 0 ≤ (7*v 0+6*v 1-6*v 2)^2 + 2*(-6*v 0+9*v 1+2*v 2)^2 +
      3*(6*v 0+2*v 1+9*v 2)^2 := by positivity
    convert h using 1 <;> norm_num [B, dotProduct, Matrix.mulVec, Fin.sum_univ_succ] <;> ring

noncomputable def tri (m : M3 ℝ) : ℝ := m 0 1*m 1 2*m 2 0

/-- Signs of three-cycle products in both eigenbases at the simple-spectrum point (1,2,3). -/
theorem negative_both_bases : tri B < 0 ∧ tri (frame.transpose*A 1 1 1*frame)<0 := by
  have eqm : frame.transpose*A 1 1 1*frame = !![229,30,-96;30,210,54;-96,54,287] := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [A,frame,Matrix.mul_apply,Fin.sum_univ_succ]
  rw [eqm]
  change (-30:ℝ)*54*96 < 0 ∧ (30:ℝ)*54*(-96) < 0
  norm_num

#print axioms BMV55.ChamberInput.chamber_psd
#print axioms BMV55.ChamberInput.negative_both_bases
end BMV55.ChamberInput


