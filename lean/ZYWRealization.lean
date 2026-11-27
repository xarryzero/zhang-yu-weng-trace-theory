import Balanced
import Mathlib.Tactic.Ring
namespace BMV55.Fiber
open ComplexConjugate
open scoped ComplexOrder

/-- Coordinates of an arbitrary Hermitian input, including singular inputs. -/
theorem herm_coordinates {B : M3 ℂ} (h : B.IsHermitian) :
    herm (B 0 0).re (B 1 1).re (B 2 2).re (B 1 2) (B 2 0) (B 0 1) = B := by
  have d (i : Fin 3) : ((B i i).re : ℂ) = B i i := h.coe_re_apply_self i
  have e (i j : Fin 3) : conj (B j i) = B i j := h.apply i j
  ext i j
  fin_cases i <;> fin_cases j <;> first | rfl | exact d _ | exact e _ _

theorem fifth_trace_real {A B : M3 ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (Matrix.trace ((A*B)^5)).im = 0 := by
  have hc : star (Matrix.trace ((A*B)^5)) = Matrix.trace ((A*B)^5) := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_pow, Matrix.conjTranspose_mul,hA.eq,hB.eq]
    calc
      ((B*A)^5).trace = (B * (A*(B*A)^4)).trace := by simp [pow_succ',Matrix.mul_assoc]
      _ = ((A*(B*A)^4)*B).trace := Matrix.trace_mul_comm _ _
      _ = ((A*B)^5).trace := by simp [pow_succ, Matrix.mul_assoc]
  have hi := congrArg Complex.im hc
  change -(Matrix.trace ((A*B)^5)).im = (Matrix.trace ((A*B)^5)).im at hi
  linarith

/-- The realization is a real matrix, and the input is an arbitrary PSD Hermitian
matrix in a simple ordered eigenbasis for A. The pencil is compared for all
three real scalar parameters. -/
theorem realization (a b c : ℝ) (ha : 0≤a) (hab : a<b) (hbc : b<c)
    (B : M3 ℂ) (hB : B.PosSemidef) :
    let A := diag3 (a:ℂ) (b:ℂ) (c:ℂ)
    ∃ C : M3 ℝ, C.PosSemidef ∧ C.transpose = C ∧
     (∀ x y z : ℝ,
       ((z:ℂ) • (1:M3 ℂ)+(x:ℂ) • A+(y:ℂ) • (C.map Complex.ofReal)).det =
       ((z:ℂ) • (1:M3 ℂ)+(x:ℂ) • A+(y:ℂ) • B).det) ∧
     (wordSum A B 5 5).trace = (wordSum A (C.map Complex.ofReal) 5 5).trace ∧
     (Matrix.trace ((A*B)^5)).re ≤ (Matrix.trace ((A*C.map Complex.ofReal)^5)).re := by
  dsimp only
  let p := (B 0 0).re
  let q := (B 1 1).re
  let s := (B 2 2).re
  have hc : herm p q s (B 1 2) (B 2 0) (B 0 1) = B := herm_coordinates hB.1
  have Hb : (herm p q s (B 1 2) (B 2 0) (B 0 1)).PosSemidef := hc.symm ▸ hB
  obtain ⟨i,j,k,hC,hpen,hmean,halt⟩ := balanced_real_representative a (b-a) (c-b) p q s
    (B 1 2) (B 2 0) (B 0 1) ha (sub_pos.mpr hab) (sub_pos.mpr hbc) Hb
  let C : M3 ℝ := cyclic3 p q s i j k i j k
  have hmap : C.map Complex.ofReal = herm p q s i j k := by
    ext e f; fin_cases e <;> fin_cases f <;> simp [C,cyclic3,herm]
  have hsym : C.transpose=C := by
    ext e f; fin_cases e <;> fin_cases f <;> rfl
  have hherm : C.IsHermitian := by
    ext e f; fin_cases e <;> fin_cases f <;> rfl
  have hcp : C.PosSemidef := by
    apply psd_transfer hC hherm
    intro t
    simp [Matrix.det_fin_three, C, herm,cyclic3,Matrix.one_apply]
  have h1 : a+(b-a)=b := by ring
  have h2 : a+(b-a)+(c-b)=c := by ring
  rw [h2,h1,hc] at hpen hmean halt
  refine ⟨C,hcp,hsym,?_,?_,?_⟩
  · intro x y z
    simpa [hmap,sub_eq_add_neg] using hpen x y z
  · simpa only [hmap] using hmean
  · simpa only [hmap] using halt

#print axioms realization
#print axioms fifth_trace_real
end BMV55.Fiber

