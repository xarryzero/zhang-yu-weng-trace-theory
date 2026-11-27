import ZYWThresholdPositive
namespace BMV55.Threshold
noncomputable section
open BMV55.Mixed BMV55.ZYWAlgebra
open BMV55.ReflectionFrame
set_option maxRecDepth 40000
set_option maxHeartbeats 5000000
lemma evaluate_word (A B : Algebra6 (M3 ℝ)) (w : List Bool) (g : Fin 6 → ℝ) :
 evaluate g (Necklace.eval A B w) = Necklace.eval (evaluate g A) (evaluate g B) w := by
  induction w with
  | nil => simp [Necklace.eval]
  | cons l w h => cases l <;> simp [Necklace.eval,h]
lemma alternating_value {H : Type*} [Monoid H] (A B : H) :
  Necklace.eval A B alternating = (A*B)^5 := by
  rw [alternating,Necklace.eval_expand]
  simp [pow_succ,mul_assoc]
lemma representative_count (i : Fin 26) : (Necklace.expand (Necklace.representative i)).count false = 5 := by
  fin_cases i <;> decide
lemma physical_defect (t : ℝ) (ht : t ≠ 0) (g : Fin 6 → ℝ) (i : Fin 26) :
 MvPolynomial.eval g (reify 7 (coords (t^2-2)) (defect i)) =
 ((t^2+2)^2)^5 *
   ((Necklace.eval (D (g 0) (g 1) (g 2)) (B t (g 3) (g 4) (g 5))
      (Necklace.expand (Necklace.representative i))).trace -
    (((D (g 0) (g 1) (g 2))*(B t (g 3) (g 4) (g 5)))^5).trace) := by
  rw [eval_reify,eval_coords]
  unfold defect plus times
  rw [ev_add,ev_scale,physical_trace _ _ _ _ _ _ _ ht,physical_trace _ _ _ _ _ _ _ ht,
    representative_count,alternating_value]
  have h : alternating.count false = 5 := by decide
  rw [h]
  push_cast
  ring
lemma pointwise_word_good (t : ℝ) (ht : t ≠ 0) (w : List Bool) (hw : Necklace.balanced w)
 (hg : ∀ i : Fin 26, Good (reify 7 (coords (t^2-2)) (defect i))) (k : E) :
 let aa' := aa P R
 let bb' := bb (S t) (T t)
 (((aa'*bb')^5) k).trace ≤ ((Necklace.eval aa' bb' w) k).trace := by
  dsimp only
  obtain ⟨i,j,ij⟩ := Necklace.classify w hw
  let scale := ((t^2+2)^2)^5
  have hs : 0 < scale := by dsimp [scale]; positivity
  let F : MV := MvPolynomial.C scale⁻¹ * reify 7 (coords (t^2-2)) (defect i)
  have hF : Good F := good_mul (good_C _ (inv_nonneg.mpr hs.le)) (hg i)
  let W := Necklace.eval (aa P R) (bb (S t) (T t)) w
  let altW := (aa P R * bb (S t) (T t))^5
  have H := coeff_nonnegative_of_witness (W-altW) F hF (by
    intro g
    simp only [F,W,altW,map_mul,MvPolynomial.eval_C,physical_defect t ht,map_sub,Matrix.trace_sub,
      evaluate_word,map_pow,evaluate_a,evaluate_b,ij,Necklace.trace_cut]
    change scale⁻¹ * (scale * _) = _
    rw [← mul_assoc,inv_mul_cancel₀ hs.ne',one_mul]) k
  change 0 ≤ (W k-altW k).trace at H
  rw [Matrix.trace_sub] at H
  exact sub_nonneg.mp H
def traceAt (k : E) : Algebra6 (M3 ℝ) →+ ℝ :=
   (Matrix.traceAddMonoidHom _ _).comp (Finsupp.applyAddHom k)
lemma sum_length_bound {α : Type*} (xs : List α) (f : α → ℝ) (c : ℝ) :
 (∀ x ∈ xs, c ≤ f x) → (xs.length : ℝ)*c ≤ (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    intro h
    have ha := h a (by simp)
    have ht := ih (fun x hx => h _ (by simp [hx]))
    simp only [List.length_cons,Nat.cast_succ,List.map_cons,List.sum_cons]
    linarith
theorem coefficientwise_of_positive_classes (t : ℝ) (ht : t ≠ 0)
  (hg : ∀ i : Fin 26, Good (reify 7 (coords (t^2-2)) (defect i))) :
  ∀ k, 0 ≤ gapCoeff t k := by
  intro k
  let a := aa P R
  let b := bb (S t) (T t)
  let f := traceAt k
  have hx := sum_length_bound Necklace.allWords (fun w => f (Necklace.eval a b w)) (f ((a*b)^5))
    (fun w hw => pointwise_word_good t ht w ((Necklace.mem_allWords w).1 hw) hg k)
  rw [Necklace.word_count] at hx
  have eq := congrArg f (Necklace.literal_word_sum a b)
  rw [map_list_sum,List.map_map] at eq
  change _ ≤ (Necklace.allWords.map (f ∘ Necklace.eval a b)).sum at hx
  rw [eq] at hx
  change (252 : ℝ) * (((a*b)^5) k).trace ≤ ((wordSum a b 5 5) k).trace at hx
  change 0 ≤ ((wordSum a b 5 5) k).trace/252 - (((a*b)^5) k).trace
  linarith
theorem coefficientwise_iff_from_classes
 (hc : ∀ i : Fin 26, pos 7 (defect i) = true) (t : ℝ) :
 (∀ k, 0 ≤ gapCoeff t k) ↔ t=0 ∨ 2≤t^2 := by
  constructor
  · exact nonnegative_coefficients_only_if t
  · rintro (rfl|ht)
    · intro k; rw [zero_all_coefficients]
    · apply coefficientwise_of_positive_classes t (fun h => by subst t; norm_num at ht)
      intro i
      exact good_reify _ _ _ (good_coords _ (sub_nonneg.mpr ht)) (hc i)
end
end BMV55.Threshold

