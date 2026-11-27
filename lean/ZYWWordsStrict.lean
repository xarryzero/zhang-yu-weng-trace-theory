import ZYWWordsCertificate
import ZYWStrata
namespace BMV55.Archive55
open ZYWAlgebra ReflectionFrame

def slot : (n : Nat) → Poly n → List Nat → Option Int
  | 0,p,[] => some p
  | n+1,p,i::rest => p[i]?.bind (fun q => slot n q rest)
  | _,_,_ => none

noncomputable def weight (v : Nat → ℝ) : List Nat → ℝ
  | [] => 1
  | i::rest => v 0 ^ i * weight (fun j => v (j+1)) rest

private theorem weight_nonneg (v : Nat → ℝ) (hv : ∀ j, 0 ≤ v j) (e : List Nat) :
    0 ≤ weight v e := by
  induction e generalizing v with
  | nil => exact zero_le_one
  | cons j es ih => exact mul_nonneg (pow_nonneg (hv _) _) (ih _ (fun j => hv (j+1)))

private theorem horner_ge {α : Type} (f : α → ℝ) (x : ℝ) (hx : 0 ≤ x) (xs : List α)
    (hf : ∀ a ∈ xs, 0 ≤ f a) : ∀ i y, xs[i]? = some y → x^i * f y ≤ horner f x xs := by
  have hnon : ∀ l : List α, (∀ a ∈ l, 0 ≤ f a) → 0 ≤ horner f x l := by
    intro l; induction l with
    | nil => simp [horner]
    | cons a rest ih => intro h; exact add_nonneg (h a (by simp)) (mul_nonneg hx (ih (fun z hz => h z (by simp [hz]))))
  induction xs with
  | nil => simp
  | cons h t ih =>
    intro i y hi
    cases i with
    | zero =>
      have eq : h = y := Option.some.inj hi
      rw [←eq,pow_zero,one_mul,horner]
      exact le_add_of_nonneg_right (mul_nonneg hx (hnon _ (fun z hz => hf z (by simp [hz]))))
    | succ i =>
      have hle := ih (fun z hz => hf z (by simp [hz])) i y hi
      rw [pow_succ',mul_assoc,horner]
      exact le_add_of_nonneg_left (hf _ (by simp)) |>.trans' (mul_le_mul_of_nonneg_left hle hx)

theorem monomial_le (n : Nat) (p : Poly n) (v : Nat → ℝ) (hv : ∀ j, 0 ≤ v j)
    (hp : pos n p = true) (e : List Nat) (z : Int) (he : slot n p e = some z) :
    weight v e * (z : ℝ) ≤ ev n v p := by
  induction n generalizing v e with
  | zero => cases e with
    | nil =>
      have hh : (p : Int) = z := Option.some.inj he
      simp [weight,ev,hh]
    | cons j es => cases he
  | succ n ih =>
    cases e with
    | nil => cases he
    | cons j es =>
      cases hg : p[j]? with
      | none => simp [slot,hg] at he
      | some q =>
        have hq := List.mem_of_getElem? hg
        have hq' := List.all_eq_true.mp hp q hq
        have hs : slot n q es = some z := by simpa [slot,hg] using he
        have hchild := ih q _ (fun j => hv (j+1)) hq' es hs
        rw [weight,mul_assoc]
        refine (mul_le_mul_of_nonneg_left hchild (pow_nonneg (hv 0) _)).trans ?_
        exact horner_ge _ _ (hv 0) _ (fun q hq => ev_nonneg n _ _ (fun j => hv (j+1)) (List.all_eq_true.mp hp q hq)) _ q hg

private theorem four_values : ∀ i : Fin 26, i ≠ 25 →
    0 < value i 8 5 5 ∧ 0 < value i 0 5 0 ∧ 0 < value i 0 0 5 ∧ 0 < value i 0 0 0 := by decide

private theorem four_slots (i : Fin 26) :
    slot 7 (certificate i) [8,0,5,0,0,5,0] = some (value i 8 5 5 : Int) ∧
    slot 7 (certificate i) [0,0,5,0,0,0,5] = some (value i 0 5 0 : Int) ∧
    slot 7 (certificate i) [0,0,0,5,0,5,0] = some (value i 0 0 5 : Int) ∧
    slot 7 (certificate i) [0,0,0,5,0,0,5] = some (value i 0 0 0 : Int) := by
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem cert_strict (i : Fin 26) (hi : i ≠ 25) (v : Nat → ℝ) (hv : ∀ j, 0 ≤ v j)
    (hw : 0 < witness (v 0) (v 2) (v 3) (v 5) (v 6)) :
    0 < ev 7 v (certificate i) := by
  obtain ⟨s1,s2,s3,s4⟩ := four_slots i
  obtain ⟨p1,p2,p3,p4⟩ := four_values i hi
  have bound (e : List Nat) (q : Nat) (hq : 0 < q) (he : slot 7 (certificate i) e = some (q : Int)) :
      weight v e ≤ ev 7 v (certificate i) := by
    have h1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    have h := monomial_le _ _ v hv (certPos i) e (q:Int) he
    push_cast at h
    exact (le_mul_of_one_le_right (weight_nonneg _ hv _) h1).trans h
  have h1 := bound _ _ p1 s1
  have h2 := bound _ _ p2 s2
  have h3 := bound _ _ p3 s3
  have h4 := bound _ _ p4 s4
  simp [weight] at h1 h2 h3 h4
  unfold witness at hw
  linarith only [h1,h2,h3,h4,hw]

end BMV55.Archive55
