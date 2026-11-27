import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Simultaneous comparison of all power sums for nonnegative triples
with fixed first and third elementary symmetric functions. -/
namespace CubicMoments
def e₂ (a b c : ℝ) := a*b+b*c+c*a
def ps (a b c : ℝ) (n : ℕ) := a^n+b^n+c^n
def step (a : ℝ) (f : ℕ → ℝ) (n : ℕ) := f (n+1)-a*f n
def diff (a b c x y z : ℝ) (n : ℕ) := ps a b c n - ps x y z n

lemma step_cube (a b c : ℝ) (f : ℕ → ℝ) (n : ℕ) :
    step c (step b (step a f)) n =
    f (n+3) - (a+b+c)*f (n+2) + e₂ a b c*f (n+1) - a*b*c*f n := by
  unfold step e₂
  ring

lemma annihilation (a b c : ℝ) (n : ℕ) :
    ps a b c (n+3) - (a+b+c)*ps a b c (n+2) + e₂ a b c*ps a b c (n+1)
      - a*b*c*ps a b c n = 0 := by
  simp only [ps,e₂,pow_add]
  ring

theorem forcing (a b c x y z : ℝ)
    (hs : a+b+c=x+y+z) (hp : a*b*c=x*y*z) (n : ℕ) :
    step c (step b (step a (diff a b c x y z))) n =
      (e₂ x y z-e₂ a b c)*ps x y z (n+1) := by
  rw [step_cube]
  unfold diff
  have hA := annihilation a b c n
  have hX := annihilation x y z n
  rw [←hs,←hp] at hX
  linarith only [hA,hX]

lemma propagate {a : ℝ} {f : ℕ → ℝ} (ha : 0≤a) (h0 : 0≤f 0)
    (h : ∀ n, 0≤step a f n) : ∀ n, 0≤f n := by
  intro n
  induction n with
  | zero => exact h0
  | succ n ih =>
    have hh := h n
    unfold step at hh
    linarith only [hh,mul_nonneg ha ih]

lemma diff0 (a b c x y z : ℝ) : diff a b c x y z 0 = 0 := by simp [diff,ps]
lemma diff1 (a b c x y z : ℝ) (hs : a+b+c=x+y+z) : diff a b c x y z 1 = 0 := by
  simp [diff,ps,hs]
lemma diff2 (a b c x y z : ℝ) (hs : a+b+c=x+y+z) :
    diff a b c x y z 2 = 2*(e₂ x y z-e₂ a b c) := by
  unfold diff ps e₂
  nlinarith only [congrArg (fun (w : ℝ) => w^2) hs]

theorem all_power_sums (a b c x y z : ℝ)
    (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (hx : 0≤x) (hy : 0≤y) (hz : 0≤z)
    (hs : a+b+c=x+y+z) (hp : a*b*c=x*y*z) (hu : e₂ a b c ≤ e₂ x y z)
    (n : ℕ) : ps x y z n ≤ ps a b c n := by
  have h3 (k : ℕ) : 0≤step c (step b (step a (diff a b c x y z))) k := by
    rw [forcing a b c x y z hs hp]
    exact mul_nonneg (sub_nonneg.mpr hu) (by unfold ps; positivity)
  have h0 : step a (diff a b c x y z) 0 = 0 := by
    simp [step,diff0,diff1 a b c x y z hs]
  have h00 : step b (step a (diff a b c x y z)) 0 = 2*(e₂ x y z-e₂ a b c) := by
    simp [step,diff0,diff1 a b c x y z hs,diff2 a b c x y z hs]
  have h2 := propagate hc (by rw [h00]; linarith only [hu]) h3
  have h1 := propagate hb (by rw [h0]) h2
  have h := propagate ha (by rw [diff0]) h1 n
  exact sub_nonneg.mp h

/-- Every order from two onward separates the triples strictly. -/
theorem all_power_sums_strict (a b c x y z : ℝ)
    (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (hx : 0≤x) (hy : 0≤y) (hz : 0≤z)
    (hs : a+b+c=x+y+z) (hp : a*b*c=x*y*z) (hu : e₂ a b c < e₂ x y z)
    (n : ℕ) : ps x y z (n+2) < ps a b c (n+2) := by
  have hsum : 0<x ∨ 0<y ∨ 0<z := by
    by_contra! h
    obtain ⟨h₁,h₂,h₃⟩ := h
    have ex := le_antisymm h₁ hx
    have ey := le_antisymm h₂ hy
    have ez := le_antisymm h₃ hz
    simp only [ex,ey,ez,e₂,mul_zero,add_zero] at hu
    nlinarith only [hu,mul_nonneg ha hb,mul_nonneg hb hc,mul_nonneg hc ha]
  have h3 (k : ℕ) : 0<step c (step b (step a (diff a b c x y z))) k := by
    rw [forcing a b c x y z hs hp]
    apply mul_pos (sub_pos.mpr hu)
    unfold ps
    rcases hsum with h|h|h <;> positivity
  have h0 : step a (diff a b c x y z) 0 = 0 := by
    simp [step,diff0,diff1 a b c x y z hs]
  have h00 : step b (step a (diff a b c x y z)) 0 = 2*(e₂ x y z-e₂ a b c) := by
    simp [step,diff0,diff1 a b c x y z hs,diff2 a b c x y z hs]
  have h2 : ∀ k, 0<step b (step a (diff a b c x y z)) k := by
    intro k
    induction k with
    | zero => rw [h00]; linarith only [hu]
    | succ k ih =>
      have hh := h3 k
      change 0 < step b (step a (diff a b c x y z)) (k+1) -
        c*step b (step a (diff a b c x y z)) k at hh
      linarith only [hh,mul_nonneg hc ih.le]
  have h1 := propagate hb (by rw [h0]) (fun k => (h2 k).le)
  have h := propagate ha (by rw [diff0]) h1 (n+1)
  have hg := h2 n
  change 0 < step a (diff a b c x y z) (n+1) - b*step a (diff a b c x y z) n at hg
  have hg' : 0<step a (diff a b c x y z) (n+1) := by
    linarith only [hg,mul_nonneg hb (h1 n)]
  change 0 < diff a b c x y z (n+2) - a*diff a b c x y z (n+1) at hg'
  apply sub_pos.mp
  change 0 < diff a b c x y z (n+2)
  linarith only [hg',mul_nonneg ha h]

#print axioms CubicMoments.all_power_sums_strict
#print axioms CubicMoments.forcing
#print axioms CubicMoments.all_power_sums
end CubicMoments

