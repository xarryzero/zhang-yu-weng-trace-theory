import ZYWWordsKronecker
namespace BMV55.Radix
open BMV55.ZYWAlgebra

/-- Kronecker variable values in precisely the coordinate order of packed. -/
def coordinate (b : Nat) : Nat → (Nat → Nat) → Nat → Int
  | 0, _, _ => 0
  | n+1,w,0 => ↑(b ^ volume n (fun j => w (j+1)))
  | n+1,w,i+1 => coordinate b n (fun j => w (j+1)) i

private theorem horner_cast {α : Type} (f : α → Int) (t : Int) (xs : List α) :
    ((evaluate t (xs.map f) : Int) : ℝ) = horner (fun x => (f x : ℝ)) (↑t) xs := by
  induction xs with
  | nil => simp [evaluate,horner]
  | cons a xs ih =>
    change ((f a + t*evaluate t (xs.map f) : Int) : ℝ) = _
    rw [Int.cast_add,Int.cast_mul,ih]
    rfl

theorem cast_packed (b n : Nat) (w : Nat → Nat) (p : Poly n) :
    ((packed b n w p : Int) : ℝ) =
    ev n (fun i => (coordinate b n w i : ℝ)) p := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih =>
    rw [packed,horner_cast]
    simp only [ih]
    rfl

@[simp] theorem packed_add (b n w x y) :
    packed b n w (add n x y) = packed b n w x + packed b n w y := by
  apply Int.cast_injective (α := ℝ)
  rw [Int.cast_add,cast_packed,cast_packed,cast_packed,ev_add]

@[simp] theorem packed_scale (b n w k x) :
    packed b n w (scale n k x) = k * packed b n w x := by
  apply Int.cast_injective (α := ℝ)
  rw [Int.cast_mul,cast_packed,cast_packed,ev_scale]

@[simp] theorem packed_shift (b n w i x) (h : i < n) :
    packed b n w (shift n i x) = coordinate b n w i * packed b n w x := by
  apply Int.cast_injective (α := ℝ)
  rw [Int.cast_mul,cast_packed,cast_packed,ev_shift _ _ _ _ h]

@[simp] theorem packed_zero (b n w) : packed b n w (z n) = 0 := by
  apply Int.cast_injective (α := ℝ)
  rw [cast_packed,Int.cast_zero,ev_z]

@[simp] theorem packed_constant (b n w k) : packed b n w (c n k) = k := by
  apply Int.cast_injective (α := ℝ)
  rw [cast_packed,ev_c]

theorem kronecker_equal (b m d : Nat) (hb : 0 < b) (hm : m < b)
    (w : Nat → Nat) (p q : Poly d)
    (hf : Fits d w (add d p (scale d (-1) q)))
    (hc : Bounded d m (add d p (scale d (-1) q)))
    (he : packed b d w p = packed b d w q) : ∀ v, ev d v p = ev d v q := by
  have h0 : packed b d w (add d p (scale d (-1) q)) = 0 := by simp [he]
  intro v
  have hr := kronecker_zero b hb m hm d w _ hf hc h0 v
  simp only [ev_add,ev_scale] at hr
  push_cast at hr
  linarith
end BMV55.Radix
