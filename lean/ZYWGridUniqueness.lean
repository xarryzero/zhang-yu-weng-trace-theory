import ZYWInterpolation
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic.Linarith
namespace ZYW.Interpolation
open Polynomial
noncomputable def atTime (c : Fin 11 → ℝ) (u : ℝ) : ℝ :=
  ∑ i, c i*u^i.val

theorem time_coefficients (c : Fin 11 → ℝ)
    (h : ∀ k : Fin 11, atTime c ((k.val:ℝ)^2-2) = 0) : ∀ k, c k = 0 := by
  classical
  let f (i : Fin 11) : Polynomial ℝ := monomial i.val (c i)
  let p : Polynomial ℝ := ∑ i, f i
  have he (x : ℝ) : p.eval x = atTime c x := by simp [p,f,atTime,eval_finset_sum]
  have hd : p.natDegree ≤ 10 :=
    natDegree_sum_le_of_forall_le _ f (fun i _ =>
      (natDegree_monomial_le (c i)).trans (Nat.le_of_lt_succ i.isLt))
  let g : Fin 11 ↪ ℝ := ⟨fun i => (i.val:ℝ)^2-2, by
    intro i j hh
    have hs : (i.val:ℝ)^2=(j.val:ℝ)^2 := sub_left_inj.mp hh
    have hij := (sq_eq_sq₀ (Nat.cast_nonneg i.val) (Nat.cast_nonneg j.val)).mp hs
    exact Fin.ext (Nat.cast_injective hij)⟩
  have hz : p = 0 := by
    by_contra hp
    have hc := Polynomial.card_le_degree_of_subset_roots (p := p) (Z := Finset.univ.map g) (by
      intro x hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
      exact (Polynomial.mem_roots hp).mpr ((he _).trans (h i)))
    simp at hc
    omega
  intro k
  have hk := congrArg (fun r : Polynomial ℝ => r.coeff k.val) hz
  simpa [p,f,finset_sum_coeff,coeff_monomial,Fin.val_inj] using hk


abbrev Tensor := Fin 21 → Fin 21 → Fin 11 → ℝ
/-- Bidegree at most (5,5) on two simplices and degree at most ten in u. -/
noncomputable def atGrid (c : Tensor) (u x y z w : ℝ) :=
  atPair (fun i => atPair (fun j => atTime (c i j) u) z w) x y

theorem grid_zero (c : Tensor)
    (h : ∀ t : Fin 11, ∀ x y : ℕ, x+y ≤ 5 → ∀ z w : ℕ, z+w ≤ 5 →
      atGrid c ((t.val:ℝ)^2-2) x y z w = 0) : ∀ i j k, c i j k = 0 := by
  intro i j k
  apply time_coefficients (c i j) _ k
  intro t
  apply simplex_coefficients (fun j => atTime (c i j) ((t.val:ℝ)^2-2)) _ j
  intro z w hzw
  exact simplex_coefficients _ (fun x y hxy => h t x y hxy z w hzw) i

theorem atTime_sub (f g : Fin 11 → ℝ) (u : ℝ) :
    atTime (fun i => f i-g i) u = atTime f u-atTime g u := by simp only [atTime,sub_mul,Finset.sum_sub_distrib]
theorem atPair_sub (f g : Fin 21 → ℝ) (x y : ℝ) :
    atPair (fun i => f i-g i) x y = atPair f x y-atPair g x y := by unfold atPair; ring

/-- Two arbitrary coefficient tensors agree everywhere if the two tables of 4851
values agree. No coefficient, including a boundary coefficient, is discarded. -/
theorem grid_unisolvent (c d : Tensor)
    (h : ∀ t : Fin 11, ∀ x y : ℕ, x+y ≤ 5 → ∀ z w : ℕ, z+w ≤ 5 →
      atGrid c ((t.val:ℝ)^2-2) x y z w = atGrid d ((t.val:ℝ)^2-2) x y z w) :
      c = d := by
  have hz : ∀ i j k, c i j k-d i j k = 0 := by
    apply grid_zero (fun i j k => c i j k-d i j k)
    intro t x y hxy z w hzw
    unfold atGrid
    simp only [atTime_sub, atPair_sub]
    exact sub_eq_zero.mpr (h t x y hxy z w hzw)
  funext i j k
  exact sub_eq_zero.mp (hz i j k)

#print axioms grid_unisolvent
end ZYW.Interpolation
