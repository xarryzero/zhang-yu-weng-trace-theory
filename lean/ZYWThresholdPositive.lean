import ZYWThresholdWitness
namespace BMV55.Threshold
noncomputable section
open BMV55.Mixed BMV55.ZYWAlgebra
def Good (p : MV) := ∀ d, 0 ≤ MvPolynomial.coeff d p
lemma good_zero : Good 0 := by intro d; simp
lemma good_C (a : ℝ) (h : 0 ≤ a) : Good (MvPolynomial.C a) := by
  intro k
  rw [MvPolynomial.coeff_C]; split <;> simp [h]
lemma good_X (j : Fin 6) : Good (MvPolynomial.X j) := by
  intro k; rw [MvPolynomial.coeff_X']; split <;> norm_num
lemma good_add {p q : MV} (hp : Good p) (hq : Good q) : Good (p+q) := by
  intro k; rw [MvPolynomial.coeff_add]; exact add_nonneg (hp k) (hq k)
lemma good_mul {p q : MV} (hp : Good p) (hq : Good q) : Good (p*q) := by
  intro k; rw [MvPolynomial.coeff_mul]
  exact Finset.sum_nonneg fun a _ => mul_nonneg (hp _) (hq _)
def phorner {α : Type} (f : α → MV) (p : MV) : List α → MV
| [] => 0
| a::as => f a+p*phorner f p as
def reify : (n : Nat) → (Nat → MV) → Poly n → MV
| 0,_,k => MvPolynomial.C (k : ℝ)
| n+1,v,xs => phorner (reify n (fun i => v (i+1))) (v 0) xs
theorem eval_reify (n : Nat) (v : Nat → MV) (g : Fin 6 → ℝ) (p : Poly n) :
 MvPolynomial.eval g (reify n v p) = ev n (fun i => MvPolynomial.eval g (v i)) p := by
  induction n generalizing v with
  | zero => simp [reify,ev]
  | succ n ih =>
    change MvPolynomial.eval g (phorner _ _ p) = horner _ _ p
    induction p with
    | nil => simp [phorner,horner]
    | cons x xs hi => simp only [phorner,horner,map_add,map_mul,hi,ih]
theorem good_reify (n : Nat) (v : Nat → MV) (p : Poly n) (hv : ∀ i, Good (v i))
  (h : pos n p = true) : Good (reify n v p) := by
  induction n generalizing v with
  | zero =>
    apply good_C
    exact_mod_cast (of_decide_eq_true h : (0 : Int) ≤ p)
  | succ n ih =>
    change Good (phorner _ _ p)
    change p.all (pos n) = true at h
    induction p with
    | nil => exact good_zero
    | cons x xs hx =>
      simp only [List.all_cons,Bool.and_eq_true] at h
      obtain ⟨a,b⟩ := h
      exact good_add (ih _ _ (fun j => hv _) a) (good_mul (hv 0) (hx b))
def coords (u : ℝ) : Nat → MV
| 0 => MvPolynomial.C u | 1 => MvPolynomial.X 0 | 2 => MvPolynomial.X 1
| 3 => MvPolynomial.X 2 | 4 => MvPolynomial.X 3 | 5 => MvPolynomial.X 4 | 6 => MvPolynomial.X 5
| _ => 0
lemma good_coords (u : ℝ) (h : 0 ≤ u) (i : Nat) : Good (coords u i) := by
  match i with
  | 0 => exact good_C _ h
  | 1 | 2 | 3 | 4 | 5 | 6 => exact good_X _
  | _ + 7 => exact good_zero
lemma eval_coords (u : ℝ) (g : Fin 6 → ℝ) : (fun i => MvPolynomial.eval g (coords u i)) =
  vals u (g 0) (g 1) (g 2) (g 3) (g 4) (g 5) := by
  funext i; match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | _+7 => simp [coords,vals]
end
end BMV55.Threshold

