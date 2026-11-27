import Mathlib.Data.Int.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

namespace BMV55.Radix

def evaluate {S : Type*} [Ring S] (b : S) (c : List ℤ) : S :=
  c.foldr (fun (d : ℤ) n => (d : S) + b*n) 0

/-- An integer Horner polynomial whose coefficients are strictly smaller in
absolute value than the base vanishes at that base only if every coefficient is zero. -/
theorem zero_coefficients (b : ℤ) (hb : b ≠ 0) (c : List ℤ)
    (bound : ∀ d ∈ c, d.natAbs < b.natAbs) (h : evaluate b c = 0) :
    ∀ d ∈ c, d = 0 := by
  induction c with
  | nil => simp
  | cons v c ih =>
    have hv : v + b * evaluate b c = 0 := h
    have hdv : b ∣ v := ⟨-evaluate b c,by linarith only [hv,mul_neg b (evaluate b c)]⟩
    have hz : v = 0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdv (bound v (by simp))
    have htail : evaluate b c = 0 := by
      rw [hz,zero_add] at hv
      exact (mul_eq_zero.mp hv).resolve_left hb
    intro d hd
    rcases List.mem_cons.mp hd with h | h
    · exact h.trans hz
    · exact ih (fun d hd => bound d (by simp [hd])) htail d h

theorem zero_polynomial (b : ℤ) (hb : b ≠ 0) (c : List ℤ)
    (bound : ∀ d ∈ c, d.natAbs < b.natAbs) (h : evaluate b c = 0) :
    ∀ (S : Type*) [Ring S] (z : S), evaluate z c = 0 := by
  have hz := zero_coefficients b hb c bound h
  intro S _ z
  clear h bound
  induction c with
  | nil => rfl
  | cons v c ih =>
    have h0 : v=0 := hz v (by simp)
    change (v : S) + z * evaluate z c = 0
    rw [h0, Int.cast_zero,ih (fun x hx => hz x (by simp [hx]))]
    simp

end BMV55.Radix
