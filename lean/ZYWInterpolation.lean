import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
namespace ZYW.Interpolation
set_option maxHeartbeats 25000000
/-- The ordinary monomial basis of the 21-dimensional triangular grid. -/
noncomputable def atPair (c : Fin 21 → ℝ) (x y : ℝ) : ℝ :=
  c 0 + c 1 * y^1 + c 2 * y^2 + c 3 * y^3 + c 4 * y^4 + c 5 * y^5 + c 6 * x^1 + c 7 * x^1 * y^1 + c 8 * x^1 * y^2 + c 9 * x^1 * y^3 + c 10 * x^1 * y^4 + c 11 * x^2 + c 12 * x^2 * y^1 + c 13 * x^2 * y^2 + c 14 * x^2 * y^3 + c 15 * x^3 + c 16 * x^3 * y^1 + c 17 * x^3 * y^2 + c 18 * x^4 + c 19 * x^4 * y^1 + c 20 * x^5
/-- Evaluations at the 21 integer points i+j ≤ 5 uniquely identify all coefficients. -/
theorem simplex_coefficients (c : Fin 21 → ℝ)
    (h : ∀ i j : ℕ, i+j ≤ 5 → atPair c i j = 0) : ∀ k, c k = 0 := by
  have v0 := h 0 0 (by decide)
  norm_num [atPair] at v0
  have v1 := h 0 1 (by decide)
  norm_num [atPair] at v1
  have v2 := h 0 2 (by decide)
  norm_num [atPair] at v2
  have v3 := h 0 3 (by decide)
  norm_num [atPair] at v3
  have v4 := h 0 4 (by decide)
  norm_num [atPair] at v4
  have v5 := h 0 5 (by decide)
  norm_num [atPair] at v5
  have v6 := h 1 0 (by decide)
  norm_num [atPair] at v6
  have v7 := h 1 1 (by decide)
  norm_num [atPair] at v7
  have v8 := h 1 2 (by decide)
  norm_num [atPair] at v8
  have v9 := h 1 3 (by decide)
  norm_num [atPair] at v9
  have v10 := h 1 4 (by decide)
  norm_num [atPair] at v10
  have v11 := h 2 0 (by decide)
  norm_num [atPair] at v11
  have v12 := h 2 1 (by decide)
  norm_num [atPair] at v12
  have v13 := h 2 2 (by decide)
  norm_num [atPair] at v13
  have v14 := h 2 3 (by decide)
  norm_num [atPair] at v14
  have v15 := h 3 0 (by decide)
  norm_num [atPair] at v15
  have v16 := h 3 1 (by decide)
  norm_num [atPair] at v16
  have v17 := h 3 2 (by decide)
  norm_num [atPair] at v17
  have v18 := h 4 0 (by decide)
  norm_num [atPair] at v18
  have v19 := h 4 1 (by decide)
  norm_num [atPair] at v19
  have v20 := h 5 0 (by decide)
  norm_num [atPair] at v20
  intro k
  fin_cases k
  · change c 0 = 0
    linear_combination (1 / 1) * v0
  · change c 1 = 0
    linear_combination (-137 / 60) * v0 + (5 / 1) * v1 + (-5 / 1) * v2 + (10 / 3) * v3 + (-5 / 4) * v4 + (1 / 5) * v5
  · change c 2 = 0
    linear_combination (15 / 8) * v0 + (-77 / 12) * v1 + (107 / 12) * v2 + (-13 / 2) * v3 + (61 / 24) * v4 + (-5 / 12) * v5
  · change c 3 = 0
    linear_combination (-17 / 24) * v0 + (71 / 24) * v1 + (-59 / 12) * v2 + (49 / 12) * v3 + (-41 / 24) * v4 + (7 / 24) * v5
  · change c 4 = 0
    linear_combination (1 / 8) * v0 + (-7 / 12) * v1 + (13 / 12) * v2 + (-1 / 1) * v3 + (11 / 24) * v4 + (-1 / 12) * v5
  · change c 5 = 0
    linear_combination (-1 / 120) * v0 + (1 / 24) * v1 + (-1 / 12) * v2 + (1 / 12) * v3 + (-1 / 24) * v4 + (1 / 120) * v5
  · change c 6 = 0
    linear_combination (-137 / 60) * v0 + (5 / 1) * v6 + (-5 / 1) * v11 + (10 / 3) * v15 + (-5 / 4) * v18 + (1 / 5) * v20
  · change c 7 = 0
    linear_combination (15 / 4) * v0 + (-77 / 12) * v1 + (47 / 12) * v2 + (-3 / 2) * v3 + (1 / 4) * v4 + (-77 / 12) * v6 + (10 / 1) * v7 + (-5 / 1) * v8 + (5 / 3) * v9 + (-1 / 4) * v10 + (47 / 12) * v11 + (-5 / 1) * v12 + (5 / 4) * v13 + (-1 / 6) * v14 + (-3 / 2) * v15 + (5 / 3) * v16 + (-1 / 6) * v17 + (1 / 4) * v18 + (-1 / 4) * v19
  · change c 8 = 0
    linear_combination (-17 / 8) * v0 + (71 / 12) * v1 + (-71 / 12) * v2 + (31 / 12) * v3 + (-11 / 24) * v4 + (71 / 24) * v6 + (-47 / 6) * v7 + (29 / 4) * v8 + (-17 / 6) * v9 + (11 / 24) * v10 + (-1 / 1) * v11 + (9 / 4) * v12 + (-3 / 2) * v13 + (1 / 4) * v14 + (1 / 6) * v15 + (-1 / 3) * v16 + (1 / 6) * v17
  · change c 9 = 0
    linear_combination (1 / 2) * v0 + (-7 / 4) * v1 + (9 / 4) * v2 + (-5 / 4) * v3 + (1 / 4) * v4 + (-7 / 12) * v6 + (2 / 1) * v7 + (-5 / 2) * v8 + (4 / 3) * v9 + (-1 / 4) * v10 + (1 / 12) * v11 + (-1 / 4) * v12 + (1 / 4) * v13 + (-1 / 12) * v14
  · change c 10 = 0
    linear_combination (-1 / 24) * v0 + (1 / 6) * v1 + (-1 / 4) * v2 + (1 / 6) * v3 + (-1 / 24) * v4 + (1 / 24) * v6 + (-1 / 6) * v7 + (1 / 4) * v8 + (-1 / 6) * v9 + (1 / 24) * v10
  · change c 11 = 0
    linear_combination (15 / 8) * v0 + (-77 / 12) * v6 + (107 / 12) * v11 + (-13 / 2) * v15 + (61 / 24) * v18 + (-5 / 12) * v20
  · change c 12 = 0
    linear_combination (-17 / 8) * v0 + (71 / 24) * v1 + (-1 / 1) * v2 + (1 / 6) * v3 + (71 / 12) * v6 + (-47 / 6) * v7 + (9 / 4) * v8 + (-1 / 3) * v9 + (-71 / 12) * v11 + (29 / 4) * v12 + (-3 / 2) * v13 + (1 / 6) * v14 + (31 / 12) * v15 + (-17 / 6) * v16 + (1 / 4) * v17 + (-11 / 24) * v18 + (11 / 24) * v19
  · change c 13 = 0
    linear_combination (3 / 4) * v0 + (-7 / 4) * v1 + (5 / 4) * v2 + (-1 / 4) * v3 + (-7 / 4) * v6 + (4 / 1) * v7 + (-11 / 4) * v8 + (1 / 2) * v9 + (5 / 4) * v11 + (-11 / 4) * v12 + (7 / 4) * v13 + (-1 / 4) * v14 + (-1 / 4) * v15 + (1 / 2) * v16 + (-1 / 4) * v17
  · change c 14 = 0
    linear_combination (-1 / 12) * v0 + (1 / 4) * v1 + (-1 / 4) * v2 + (1 / 12) * v3 + (1 / 6) * v6 + (-1 / 2) * v7 + (1 / 2) * v8 + (-1 / 6) * v9 + (-1 / 12) * v11 + (1 / 4) * v12 + (-1 / 4) * v13 + (1 / 12) * v14
  · change c 15 = 0
    linear_combination (-17 / 24) * v0 + (71 / 24) * v6 + (-59 / 12) * v11 + (49 / 12) * v15 + (-41 / 24) * v18 + (7 / 24) * v20
  · change c 16 = 0
    linear_combination (1 / 2) * v0 + (-7 / 12) * v1 + (1 / 12) * v2 + (-7 / 4) * v6 + (2 / 1) * v7 + (-1 / 4) * v8 + (9 / 4) * v11 + (-5 / 2) * v12 + (1 / 4) * v13 + (-5 / 4) * v15 + (4 / 3) * v16 + (-1 / 12) * v17 + (1 / 4) * v18 + (-1 / 4) * v19
  · change c 17 = 0
    linear_combination (-1 / 12) * v0 + (1 / 6) * v1 + (-1 / 12) * v2 + (1 / 4) * v6 + (-1 / 2) * v7 + (1 / 4) * v8 + (-1 / 4) * v11 + (1 / 2) * v12 + (-1 / 4) * v13 + (1 / 12) * v15 + (-1 / 6) * v16 + (1 / 12) * v17
  · change c 18 = 0
    linear_combination (1 / 8) * v0 + (-7 / 12) * v6 + (13 / 12) * v11 + (-1 / 1) * v15 + (11 / 24) * v18 + (-1 / 12) * v20
  · change c 19 = 0
    linear_combination (-1 / 24) * v0 + (1 / 24) * v1 + (1 / 6) * v6 + (-1 / 6) * v7 + (-1 / 4) * v11 + (1 / 4) * v12 + (1 / 6) * v15 + (-1 / 6) * v16 + (-1 / 24) * v18 + (1 / 24) * v19
  · change c 20 = 0
    linear_combination (-1 / 120) * v0 + (1 / 24) * v6 + (-1 / 12) * v11 + (1 / 12) * v15 + (-1 / 24) * v18 + (1 / 120) * v20

/-- The 11 nodes used for the reflection parameter after shifting by two. -/
def shiftedNodes : Finset ℤ := {-2,-1,2,7,14,23,34,47,62,79,98}
theorem shiftedNodes_card : shiftedNodes.card = 11 := by decide
theorem reflection_nodes_complete {p : Polynomial ℤ} (hd : p.natDegree ≤ 10)
    (hz : ∀ x ∈ shiftedNodes, p.eval x = 0) : p = 0 := by
  by_contra hn
  have h := Polynomial.card_le_degree_of_subset_roots (p := p) (Z := shiftedNodes)
    (fun x hx => (Polynomial.mem_roots hn).2 (hz x hx))
  rw [shiftedNodes_card] at h
  omega
/-- Tensor-product uniqueness, reusable at three independent groups of coordinates.
    Each axis is specified by an evaluating set and its uniqueness theorem. -/
theorem product_grid_unique {X Y Z : Type*} {F : X → Y → Z → ℝ}
    {I : Set X} {J : Set Y} {K : Set Z}
    (hx : ∀ y z, (∀ x ∈ I, F x y z = 0) → ∀ x, F x y z = 0)
    (hy : ∀ x z, (∀ y ∈ J, F x y z = 0) → ∀ y, F x y z = 0)
    (hz : ∀ x y, (∀ z ∈ K, F x y z = 0) → ∀ z, F x y z = 0)
    (grid : ∀ x ∈ I, ∀ y ∈ J, ∀ z ∈ K, F x y z = 0) :
    ∀ x y z, F x y z = 0 := by
  intro x y z
  exact hx y z (fun i hi => hy i z (fun j hj => hz i j (grid i hi j hj) z) y) x
#print axioms simplex_coefficients
#print axioms reflection_nodes_complete
#print axioms product_grid_unique
end ZYW.Interpolation
